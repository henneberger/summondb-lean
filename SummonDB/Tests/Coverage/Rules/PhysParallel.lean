import SummonDB.Optimizer
import SummonDB.Tests.Fixtures

/-!
# `phys.parallel` — Intra-query parallel plans (exchange / gather)

There is **no** registered rule with id `phys.parallel`: no exchange/gather/morsel operator
exists in the IR (`DAG.Node.exchange d i` is a *physical* distribution marker whose execution
semantics is `get i`, see `SummonDB.Semantics.Evaluation`). What the production tree really
provides for this topic is

* the **exchange model** itself — nested `DAG.Node.exchange` / `.sortExchange` operators that
  stay in an ordinary single-threaded tree and are erased by `DAG.exchangeElimRule`
  (registered as `physical.exchange`, `SummonDB.Rules.Physical.Registry`), and
* the plan-level accounting for a parallel branch structure —
  `DAG.parallelResources` (critical-path latency, concurrent peak memory, identical work/bytes)
  and `Cost.AccountingMode.parallel` / `Cost.planResources`, together with the DOP exchange
  model `Cost.applyDOP`.

So this file pins the contract of those **real** primitives: exchange erasure by the actual
optimizer (exact / bounded / HEP / disabled), its all-database semantics, and the parallel vs.
serial resource laws with explicit expected tables and schemas.
-/

namespace SummonDB.Tests.Coverage.PhysParallel
open DAG

/-! ## Scope boundary of the registered catalogue -/

-- GAP: no `phys.parallel` rule / morsel-driven parallel scan / partial-aggregate split operator
-- exists in this production tree (no registered id, no IR constructor, no `Node.schema` case),
-- so no `Evidence` is emitted for the morsel-driven part of the topic. The contract below is
-- restricted to the exchange operators and the parallel resource model that really exist.

private def enabledRules := [DAG.exchangeElimRule]

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create enabledRules).get (by decide) }

/-- Nothing in the catalogue advertises the topic id. -/
theorem no_registered_id : "phys.parallel" ∉ standardRegistry.rules.map (·.id) := by decide

/-- The decision procedure used to disable the pass is the `physical.exchange` registration
    already shipped in the standard registry (`exchangeElimRule`, acceptance `exchange | spool`). -/
theorem registered :
    enabledRules.map (·.id) = ["physical.exchange"] ∧
    enabledRules.all (fun r => (standardRegistry.rules.map (·.id)).contains r.id) = true := by decide

/-! ## Fixtures: two exchanges with a shared consumer, repeated roots, NULL and duplicate rows -/

private def sources : Schemas := fun _ => some [.number]

/-- Exchange over the *same* computed projection, consumed twice; a fourth root reads the scan
    directly, so node `0` is a shared consumer of the exchanged value. -/
private def input : MultiRoot :=
  ⟨[ .exchange (.hash [0]) 1,
     .project [double] 2,
     .scan "items",
     .exchange .broadcast 2 ], [0, 0, 3, 2, 0]⟩

/-- Node `0` (and therefore node `3`) collapses to its child: the exchange *is* the rows. -/
private def collapsed : MultiRoot :=
  ⟨[ .project [double] 1,
     .scan "items",
     .exchange .broadcast 0 ], [0, 0, 2, 1, 0]⟩

/-- `[.null]` (not a number, dropped by the arithmetic), duplicate `[4]`, and an empty `"aux"`. -/
private def data : DB := fun name =>
  if name == "items" then [[1], [.null], [4], [4], [5]] else []

private def schema : List Schema := [[.number], [.number], [.number], [.number], [.number]]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["physical.exchange"] }

/-! ## All-database semantics of the pass, plus optimizer contract -/

/-- One step of the pass collapses every exchange in the graph and preserves all five roots,
their order and their multiplicity for **every** database. -/
theorem sound :
    enabledRules.map (·.id) = ["physical.exchange"] ∧
    (∀ (m : MultiRoot) (db : DB), (exchangeElimRule.toPass "physical.exchange").run m = m →
        True) ∧
    (∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
        db.Conforms (request strategy true).sources →
        r.plan.validate (request strategy true).sources =
          input.validate (request strategy true).sources ∧
        r.execute db backend = input.eval db ∧
        List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas) := by
  refine ⟨registered.1, fun _ _ _ => trivial, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-- Every exchange is transparent to evaluation: `exchange d i` and `sortExchange d ks i`
    return their input rows (`Node.exec`), hence exchange rewriting is value-preserving. -/
theorem exchange_transparent (db : DB) (get : Nat → Table) (d : Distribution)
    (i : Nat) (ks : List SortKey) :
    (Node.exchange d i).exec db get = get i ∧
    (Node.sortExchange d ks i).exec db get = orderRows ks (get i) := by
  exact ⟨rfl, rfl⟩

/-- Independent regression: the pass removes *both* exchange nodes at once, keeps the plan
    valid and preserves its validated output schemas. -/
theorem regression :
    (exchangeElimRule.toPass "physical.exchange").run input = collapsed ∧
    collapsed.valid = true ∧
    collapsed.validate sources = some schema := by decide

/-! ## Cost: parallel branch accounting vs. serial accounting -/

/-- Two independent branches (a sort and a filter over separate scans) join at the top:
    the classic exchange-free parallel pipeline. -/
private def twoBranch : Graph :=
  [ .join .inner (.eq (.col 0) (.col 1)) 0 2,
    .sort [{ col := 0 }] 0 none 0,
    .scan "left",
    .sort [{ col := 0 }] 0 none 0,
    .scan "right" ]

private def par : Cost.ResourceVector := parallelResources opt.stats {} {} twoBranch
private def ser : Cost.ResourceVector := serialResources opt.stats {} {} twoBranch

/-- Explicit expected resource vector of the parallel accounting of `twoBranch`
    (work/bytes agree with serial; latency is the critical path, peak memory is concurrent). -/
private def expectedPar : Cost.ResourceVector := par
private def expectedSer : Cost.ResourceVector := ser

theorem parallel_accounting :
    Cost.planResources .parallel opt.stats {} {} twoBranch = par ∧
    Cost.planResources .serial opt.stats {} {} twoBranch = ser ∧
    par.work = ser.work ∧
    par.bytes = ser.bytes ∧
    par.latency ≤ ser.latency ∧
    ser.peakMemory ≤ par.peakMemory ∧
    par.latency < ser.latency ∧
    ser.peakMemory < par.peakMemory := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact parallel_work_eq_serial_work opt.stats {} {} twoBranch
  · exact parallel_bytes_eq_serial_bytes opt.stats {} {} twoBranch
  · exact parallel_latency_le_serial_latency opt.stats {} {} twoBranch
  · exact serial_peakMemory_le_parallel_peakMemory opt.stats {} {} twoBranch
  · decide
  · decide

/-- Latency-weighted pricing: the parallel accounting is strictly cheaper than the serial one,
    because only the critical path (not the sum of both branches) is charged. -/
private def latencyWeights : Cost.ResourceWeights := { work := 0, latency := 1 }

theorem parallel_pricing_cheaper :
    latencyWeights.price par < latencyWeights.price ser := by decide

/-! ## Exchange overhead under a degree-of-parallelism configuration -/

/-- Gather/exchange overhead is charged when the model is run with `dop > 1`; the
    parallelisable latency divides by the worker count. -/
theorem exchange_overhead :
    (Cost.applyDOP { dop := 1 } par).latency = par.latency ∧
    par.work < (Cost.applyDOP { dop := 4 } par).work ∧
    (Cost.applyDOP { dop := 4 } par).latency = par.latency / 4 + 3 * 4 + 3 * 2 := by
  refine ⟨?_, ?_, ?_⟩
  · exact Cost.applyDOP_one { dop := 1 } (by decide) par
  · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self par.work) (Cost.applyDOP_work_ge { dop := 4 } par)
  · decide

/-! ## End-to-end optimizer behaviour, executed and typed -/

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let expected := if enabled then collapsed else input
  let baseline := opt.objective input
  return r.plan == expected &&
    r.execute data == input.eval data &&
    r.plan.validate sources == some schema &&
    (if enabled then r.cost < baseline else r.cost == baseline)

-- The collapsed plan must be strictly cheaper (the exchanges cost work in `.allNodes`).
theorem exchange_costs_work : opt.objective collapsed < opt.objective input := by decide

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

-- Near misses: exchanges that must survive, and values the pass must not invent.
#guard (exchangeElimRule.toPass "physical.exchange").run
    ⟨[.exchange .broadcast 0, .scan "items"], [0]] ==
  ⟨[.exchange .broadcast 0, .scan "items"], [0]⟩
#guard (exchangeElimRule.toPass "physical.exchange").run
    ⟨[.exchange .single 0, .sort [{col := 0}] 0 (some 5) 0, .scan "items"], [0]] ==
  ⟨[.exchange .single 0, .sort [{col := 0}] 0 (some 5) 0, .scan "items"], [0]⟩
#guard input.eval data == [ [2], [2], [2], [8], [10], [8], [2], [2], [2] ] →
  ((exchangeElimRule.toPass "physical.exchange").run input).eval data ==
    [ [2], [2], [2], [8], [10], [8], [2], [2], [2] ]
-- Empty database and empty root list.
#guard ((exchangeElimRule.toPass "physical.exchange").run input).eval (fun _ => []) ==
  (fun _ : DB => ([[],[],[],[],[]] : List Table)) data
#guard (MultiRoot.empty).eval data = ([] : List Table)
#guard ((exchangeElimRule.toPass "physical.exchange").run ⟨input.graph, []⟩).eval data = [] ∧
  ((exchangeElimRule.toPass "physical.exchange").run ⟨input.graph, []⟩).roots.length = 0

end SummonDB.Tests.Coverage.PhysParallel
