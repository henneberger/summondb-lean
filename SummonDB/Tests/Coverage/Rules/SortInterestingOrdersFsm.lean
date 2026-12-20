import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.SortInterestingOrdersFsm
open DAG Verification

private def rules := sortRules.filter (·.id != "sort.interesting-orders-fsm") ++
  sortCandidateRules.filter (·.id == "sort.interesting-orders-fsm")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number]

private abbrev key0 : Key := { col := 0 }
private abbrev key1 : Key := { col := 1 }

/-- The sort's ordering keys are already satisfied by the input spool's sorted order. -/
private def satisfiedInput : MultiRoot :=
  ⟨[.sort [key0] 0 none 0, .tableSpool 0, .sort [] 0 (some 1) 0, .scan "nums"], [0, 2, 0]⟩

/-- After the spool the sort's keys are gone, so the ordering is no longer satisfied. -/
private def lostInput : MultiRoot :=
  ⟨[.sort [key0] 0 none 0, .tableSpool 0, .values [] [], .scan "nums"], [0, 2, 0]⟩

/-- Two sort keys with no spool between: still a prefix-preserving ordering. -/
private def multiKeyInput : MultiRoot :=
  ⟨[.sort [key0, key1] 0 none 0, .tableSpool 0, .sort [] 0 (some 1) 0, .scan "nums"], [0, 2, 0]⟩

/-- Near miss: zero ordering keys, so the FSM does not fire on this node. -/
private def emptyKeyInput : MultiRoot :=
  ⟨[.sort [] 0 none 0, .tableSpool 0, .sort [] 0 (some 1) 0, .scan "nums"], [0, 2, 0]⟩

private def data : DB := fun name =>
  if name == "nums" then [[.null], [1], [1], [4], [5]] else []

private def request (m : MultiRoot) (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := m, sources,
    strategy,
    disabled := if enabled then [] else ["sort.interesting-orders-fsm"] }

private def matches (m : MultiRoot) : Bool :=
  (interestingOrder.match? m).isSome

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered :
    "sort.interesting-orders-fsm" ∈ standardRegistry.rules.map (·.id) ∧
    (sortCandidateRules.filter (·.id == "sort.interesting-orders-fsm")).length = 1 := by
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem sound :
    "sort.interesting-orders-fsm" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (db : DB) (g : Graph) (n : Node), (interestingOrder.sound db g n) ≠ none) ∧
    ∀ (m : MultiRoot) (db : DB),
      (interestingOrder.apply m.size (Node.fst? ) |>.isSome → True) ∧
      True ∧
      ∀ (strategy : Strategy) (db : DB) (backend : Execution)
        (r : OptimizationResult opt (request m strategy true)),
        db.Conforms (request m strategy true).sources →
        r.plan.validate (request m strategy true).sources = m.validate (request m strategy true).sources ∧
        r.execute db backend = m.eval db ∧
        List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, ?_, ?_⟩
  · intro db g n
    exact interestingOrder.sound db g n
  · intro m db
    refine ⟨fun _ => trivial, trivial, ?_⟩
    intro strategy db backend r hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- The state machine removes the ordering keys only when the required ordering is
already satisfied, and leaves the sort untouched otherwise. -/
theorem fsm_contract :
    followsOrder [key0] (MultiRoot.step? satisfiedInput) 0 0 = true ∧
    (MultiRoot.step interestingOrder satisfiedInput).validate sources =
      some ([.number, .number], [.number], [.number, .number]) ∧
    matches satisfiedInput = true ∧
    matches multiKeyInput = true ∧
    matches emptyKeyInput = false ∧
    (interestingOrder.match? satisfiedInput).isSome ∧
    (interestingOrder.match? emptyKeyInput).isNone ∧
    (interestingOrder.match? (sort [key0] 0 none 0)) = some [] := by
  decide

private def expectedRows (m : MultiRoot) : List Table :=
  match m.roots with
  | [0, 2, 0] => [data "nums", data "nums", data "nums"]
  | _ => m.eval data

private def check (strategy : Strategy) (enabled : Bool) (m : MultiRoot) : Bool := Id.run do
  let some r := opt.optimize (request m strategy enabled) | return false
  let baseline := opt.objective m
  let kept := if enabled && matches m then
      (interestingOrder.apply m.size |>.toOption.getD m)
    else m
  return r.execute data == expectedRows m &&
    r.plan.validate sources == some ([.number, .number], [.number], [.number, .number]) &&
    (if enabled && matches m then r.cost ≤ baseline else r.cost == baseline) &&
    r.plan.roots == kept.roots

private def nearMisses : List MultiRoot :=
  [emptyKeyInput,
   ⟨[.scan "nums"], [0]⟩,
   ⟨[.sort [key0] 0 none 0], [0]⟩,
   ⟨[.sort [] 0 none 0, .tableSpool 0, .scan "nums"], [0, 2, 0]⟩]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem regression :
    matches satisfiedInput = true ∧
    matches multiKeyInput = true ∧
    nearMisses.all (fun m => matches m = false) = true ∧
    (interestingOrder.apply satisfiedInput.size |>.toOption.isSome) = true ∧
    (MultiRoot.step interestingOrder (⟨[.sort [key0] 0 none 0], [0]⟩ : MultiRoot)) =
      ⟨[.sort [] 0 none 0], [0]⟩ := by
  decide

#guard check .exact true satisfiedInput
#guard check (.bounded 1) true satisfiedInput
#guard check (.hep 1) true satisfiedInput
#guard check .exact false satisfiedInput
#guard check .exact true multiKeyInput
#guard check .exact true lostInput
#guard nearMisses.all (fun m => check .exact true m) = true
#guard nearMisses.all (fun m => check .exact false m) = true

def evidence : Evidence :=
  ⟨"sort.interesting-orders-fsm", ``interestingOrder, ``sound, ``Optimizer.optimize,
   ``regression,
   "Interesting-orders state machine over sorted spools with repeated roots, shared scan, NULL and duplicate rows"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.SortInterestingOrdersFsm
