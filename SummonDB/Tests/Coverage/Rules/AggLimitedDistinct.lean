import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.AggLimitedDistinct
open DAG Verification

private def rules := standardRegistry.rules.filter (·.id == "agg.limited-distinct")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def src : Schemas := fun _ => some [.number]
private def noSort : Schemas := fun _ => some [.number]

private def input (offset : Nat) (fetch : Option Nat) (distinctLeft : Bool) : MultiRoot :=
  ⟨[.sort [] offset fetch 0, if distinctLeft then .union false 0 0 else .union true 0 0,
    .scan "nums"], [0, 0, 0]⟩

private def pushed (offset : Nat) (fetch : Option Nat) (distinctLeft : Bool) : Graph :=
  [.sort [] offset fetch 0, if distinctLeft then .union true 0 0 else .union false 0 0,
    .scan "nums"]

private def guarded (offset : Nat) (fetch : Option Nat) : Bool :=
  match fetch with
  | some 1 => offset == 0
  | _ => false

private def expectedPlan (offset : Nat) (fetch : Option Nat) (d : Bool) : MultiRoot :=
  if guarded offset fetch then ⟨pushed offset fetch true, [0, 0, 0]⟩
  else ⟨[.sort [] offset fetch 0, .union d 0 0, .scan "nums"], [0, 0, 0]⟩

private def data : DB := fun _ => [[3], [3], [.null], [1], [1], [.null], [5]]
private def emptyDB : DB := fun _ => []

private def expectedRows : Table := [[3]]

private def request (offset : Nat) (fetch : Option Nat) (strategy : Strategy) (enabled : Bool) :
    OptimizationRequest :=
  { plan := input offset fetch false, sources := src, strategy,
    disabled := if enabled then [] else ["agg.limited-distinct"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "agg.limited-distinct" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "agg.limited-distinct" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (limitedDistinct.run m).eval db = m.eval db) ∧
    ∀ (q : OptimizationRequest) (r : OptimizationResult opt q) (db : DB) (backend : Execution),
      db.Conforms q.sources →
      r.plan.validate q.sources = q.original.schemas ∧
      r.execute db backend = q.plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => limitedDistinct.preserves db m, ?_⟩
  intro q r db backend hd
  refine ⟨?_, r.execute_correct db backend, ?_⟩
  · rw [r.typed]
    exact r.input.schema_eq
  · rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem regression :
    MultiRoot.step limitedDistinct (input 0 (some 1) false) = ⟨pushed 0 (some 1) true, [0, 0, 0]⟩ ∧
    (⟨pushed 0 (some 1) true, [0, 0, 0]⟩).validate src =
      some [[.number], [.number], [.number]] ∧
    (MultiRoot.step limitedDistinct (input 0 (some 1) false)).eval data = expectedRows ∧
    (MultiRoot.step limitedDistinct (input 2 (some 1) false)) = input 2 (some 1) false ∧
    (MultiRoot.step limitedDistinct (input 0 (some 2) false)) = input 0 (some 2) false ∧
    (MultiRoot.step limitedDistinct (input 0 none false)) = input 0 none false ∧
    (MultiRoot.step limitedDistinct (input 0 (some 1) true)) = input 0 (some 1) true := by
  decide

private def check (offset : Nat) (fetch : Option Nat) (strategy : Strategy) (enabled : Bool) : Bool :=
  Id.run do
  let some r := opt.optimize (request offset fetch strategy enabled) | return false
  let plan := expectedPlan offset fetch false
  let rows := (input offset fetch false).eval data
  let rowsOK := if guarded offset fetch then rows == expectedRows else rows == []
  let shape := r.plan == plan
  let costOK :=
    if guarded offset fetch && enabled then r.cost < opt.objective (input offset fetch false)
    else r.cost == opt.objective (input offset fetch false)
  let schema := r.plan.validate src == some [[.number], [.number], [.number]]
  let exec := r.execute data .native == rows
  return shape && costOK && schema && exec && rowsOK

#guard check 0 (some 1) .exact true
#guard check 0 (some 1) (.bounded 1) true
#guard check 0 (some 1) (.hep 1) true
#guard check 0 (some 1) .exact false

#guard check 2 (some 1) .exact true
#guard check 0 (some 2) .exact true
#guard check 0 none .exact true
#guard check 0 (some 0) .exact true
#guard check 1 (some 1) (.bounded 1) true
#guard check 0 (some 1) (.hep 0) true

#guard Id.run do
  let some r := opt.optimize (request 0 (some 1) .exact true) | return false
  return r.execute emptyDB .native == [] &&
    r.plan == ⟨pushed 0 (some 1) true, [0, 0, 0]⟩ &&
    r.plan.validate src == some [[.number], [.number], [.number]]

#guard Id.run do
  let some r := opt.optimize (request 0 (some 1) .exact true) | return false
  return (r.execute [[3], [3], [.null], [1], [1], [.null], [5]] .native) == expectedRows &&
    (input 0 (some 1) false).eval [[3], [3], [.null], [1], [1], [.null], [5]] == expectedRows

def evidence : Evidence :=
  ⟨"agg.limited-distinct", ``limitedDistinct, ``sound, ``Optimizer.optimize, ``regression,
   "LIMIT 1 unordered FIRST over UNION DISTINCT stops after the first distinct row for exact, bounded, hep and disabled schedules with NULLs, duplicates and empty input"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.AggLimitedDistinct
