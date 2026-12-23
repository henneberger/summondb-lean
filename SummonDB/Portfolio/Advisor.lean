import SummonDB.Portfolio.State

/-! Joint admission for a finite workload. A consumer is one root execution
(or a group of identical executions with costs summed over all repeats).
A route must cover the full root, including any uncached work. Matching
SQL semantics and estimating physical costs are caller responsibilities. -/

namespace SummonDB.Portfolio

structure Producer where
  id : String
  bytes : Nat
  /-- Total build and maintenance cost over the planning horizon. -/
  cost : Nat
  deriving Repr, Inhabited

structure Route where
  id : String
  consumer : Nat
  needs : List String
  /-- Residual cost in the same units and horizon as Producer.cost. -/
  cost : Nat
  deriving Repr, Inhabited

structure Decision where
  states : List String
  /-- Ordered like the direct costs. "direct" means the ordinary plan. -/
  routes : List String
  bytes : Nat
  cost : Nat
  lowerBound : Nat
  deriving Repr, BEq, Inhabited

open Compiler.StatePortfolio

/-- The bounded search seeds a greedy incumbent. Start with high standalone
savings per byte. A producer used only in combinations remains eligible. -/
private def prioritize (direct : Array Nat) (producers : Array Producer)
    (routes : List Route) : Array Producer :=
  let ranked := producers.map fun s =>
    let reads := routes.foldl (fun a r =>
      if r.needs == [s.id] then
        a.modify r.consumer (min r.cost)
      else a) direct
    let gain := direct.toList.sum - (reads.toList.sum + s.cost)
    (s, gain)
  let sorted := ranked.toList.mergeSort fun (s,x) (t,y) =>
    decide (x * max 1 t.bytes ≥ y * max 1 s.bytes)
  (sorted.map Prod.fst).toArray

def problem (direct : Array Nat) (producers : Array Producer)
    (routes : List Route) (budget : Nat) : Problem :=
  { base := ⟨"direct", 0, 0, 0, 0, direct, 0⟩
    candidates := (prioritize direct producers routes).map fun s =>
      ⟨s.id, s.bytes, 0, 0, 0, #[], s.cost⟩
    maxStates := producers.size
    maxBytes := some budget
    maxWrites := none
    maxNetworkBytes := none
    prices := ⟨0, 0, 0, 1, 0⟩
    joint := routes.map fun r => ⟨r.id, r.consumer, r.needs, r.cost⟩ }

/-- Validate the route catalogue before solving. The certificate from
`solve` bounds the optimum even when the search runs out of fuel. -/
def choose (direct : Array Nat) (producers : Array Producer)
    (routes : List Route) (budget : Nat) (nodes : Nat := 512) : Except String Decision := do
  let ids := producers.toList.map Producer.id
  unless ids.Nodup do throw "duplicate producer id"
  let keys := routes.map fun r => (r.consumer, r.id)
  unless keys.Nodup do throw "duplicate route id for consumer"
  for r in routes do
    if r.id == "direct" then throw "reserved route id 'direct'"
    if r.consumer >= direct.size then throw s!"unknown consumer {r.consumer}"
    for dep in r.needs do
      unless ids.contains dep do throw s!"unknown producer {dep} in {r.id}"
  let p := problem direct producers routes budget
  let run := fun (p : Problem) =>
    let result := (solve p nodes).result
    let price := fun (xs : List Nat) =>
      let plan := assign p xs
      -- A cutoff can leave a no-longer-used producer in the incumbent. Keep
      -- the chosen routes and pay only for their union of dependencies.
      let chosen := plan.routes.map Assignment.id
      let required := routes.filter (fun r => chosen[r.consumer]? == some r.id)
        |>.flatMap Route.needs
      let states := plan.states.filter fun s => required.contains s.id
      Decision.mk (states.map Path.id) chosen (states.map Path.bytes).sum
        ((states.map Path.maintenanceReads).sum + (plan.routes.map Assignment.volume).sum)
        (bounds result).lower
    -- A bounded search may leave a smaller overlapping producer in
    -- the incumbent to save a few reads despite its extra build cost.
    -- Reassign all readers after each tentative removal, including pairs.
    let initial := price result.selected
    if initial.cost == initial.lowerBound then initial else
      let pruned := result.selected.foldl (fun (acc : List Nat × Decision) i =>
        let xs := acc.1.erase i
        let trial := price xs
        if trial.cost < acc.2.cost || (trial.cost == acc.2.cost && trial.bytes < acc.2.bytes)
          then (xs,trial) else acc) (result.selected,initial)
      pruned.2
  let first := run p
  if first.cost == first.lowerBound then return first
  -- A high savings/byte shared producer can prevent the greedy seed from
  -- taking a cheaper combination. Try the same catalogue with private
  -- producers first. Both searches have the same feasible subsets.
  let (single,shared) := p.candidates.partition fun s =>
    (routes.filter (·.needs.contains s.id)).length <= 1
  if single.isEmpty || shared.isEmpty then return first
  let second := run {p with candidates := single ++ shared}
  let best := if second.cost < first.cost then second else first
  return {best with lowerBound := max first.lowerBound second.lowerBound}

-- Rank the joint winners against the best already available
-- route for each consumer. Re-solve with the winner and existing states
-- so deferred replacements cannot evict a useful existing producer.
private def schedule (direct : Array Nat) (offers : Array Producer) (routes : List Route)
    (budget slowdown : Nat) (background : Bool) (fuel : Nat) : Except String (Decision × List String) := do
  let joint ← choose direct offers routes budget fuel
  unless background do return (joint,[])
  let ready := (offers.filter (·.cost == 0)).toList.map Producer.id
  let current := routes.foldl (fun costs r =>
    if r.needs.all ready.contains then costs.modify r.consumer (min r.cost) else costs) direct
  -- Keep dependencies of one route together. A pair whose individual
  -- readers are unprofitable can still pay for the combined join.
  let active := routes.filter (fun r => joint.routes[r.consumer]? == some r.id)
  let pending := (active.map fun r => r.needs.filter (!ready.contains ·)).eraseDups.filter (!·.isEmpty)
  let scored := pending.map fun needs =>
    let gain := active.foldl (fun g r =>
      if r.needs.all (fun id => ready.contains id || needs.contains id) && !r.needs.all ready.contains then
        g + (current[r.consumer]! - r.cost) else g) 0
    let setup := (offers.toList.filter (fun p => needs.contains p.id)).map Producer.cost |>.sum
    (Producer.mk (String.intercalate "+" needs) 0 setup,gain)
  let ranked := scored.mergeSort fun (a,x) (b,y) =>
    if x * b.cost == y * a.cost then decide (a.id ≤ b.id)
    else decide (x * b.cost > y * a.cost)
  -- Mild contention raises the return required for a build. A blanket
  -- pause after every slow interval starves high-value producers. Batch
  -- two independent builds only with a backlog and no pressure.
  let slots := if slowdown > 400 then 0 else if slowdown > 125 || ranked.length < 3 then 1 else 2
  let winners := ranked.filter fun (p,gain) => gain * 100 > p.cost * max 100 slowdown
  let selected := (winners.take slots).flatMap (fun p => p.1.id.splitOn "+") |>.eraseDups
  if joint.states.all (fun id => selected.contains id || ready.contains id) then return (joint,[])
  let allowed := selected ++ ready
  let now ← choose direct (offers.filter fun p => allowed.contains p.id)
    (routes.filter fun r => r.needs.all allowed.contains) budget fuel
  return (now, ranked.filterMap fun (p,_) => if now.states.contains p.id then none else some p.id)

/-- Sole workload admission entry for both bound cuts and SQL producers. -/
def admit (direct : Array Nat) (producers : Array Producer) (options : List Route)
    (budget : Nat) (slowdown := 100) (background := false) (sharedOnly := false)
    (fuel := 128) : Except String (Decision × List String) := do
  let mut offers := producers
  let mut routes := options
  -- A smaller overlapping view can steal readers from a broader one.
  -- Reassign the portfolio after dropping underused producers, so displaced
  -- consumers can still take a shared route. Count both ends of each pair.
  let mut (decision,deferred) ← schedule direct offers routes budget slowdown background fuel
  if sharedOnly then
    for _ in [:offers.size] do
      let orphaned := decision.states.filter fun k =>
        (decision.routes.filter (fun route => (route.splitOn "+").contains k)).length < 2
      if orphaned.isEmpty then break
      -- If a broad view lost readers to a strict subset, retry without
      -- that subset first. Otherwise removing the broad view would
      -- strand exactly the readers that have no other shared choice.
      let covers := fun id => (routes.filterMap fun r =>
        if r.needs == [id] then some r.consumer else none).eraseDups
      let narrow := decision.states.filter fun k =>
        let ks := covers k
        !ks.isEmpty && orphaned.any fun id =>
          let all := covers id
          ks.length < all.length && ks.all all.contains
      let discard := if narrow.isEmpty then orphaned else narrow
      offers := offers.filter fun p => !discard.contains p.id
      routes := routes.filter fun r => !r.needs.any discard.contains
      let (next,pending) ← schedule direct offers routes budget slowdown background fuel
      decision := next
      deferred := pending
  return (decision,deferred)

end SummonDB.Portfolio
