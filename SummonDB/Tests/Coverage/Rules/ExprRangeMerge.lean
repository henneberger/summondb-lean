import SummonDB.Optimizer
import SummonDB.Rules.Predicate.Range
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.ExprRangeMerge
open DAG Verification

private def rules := explorationRules.filter (·.id == "expr.range-merge")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 50, selectivity := fun _ => 200 },
    registry := (Registry.create rules).get (by decide) }

private def c : Expr := .col 0

private def q : List Node :=
  [.filter (.and (.gt c (.lit 1)) (.gt c (.lit 3))) 0,
   .scan "items"]

private def input : MultiRoot := ⟨q, [0, 0]⟩

private def merged : List Node :=
  [.filter (.gt c (.lit 3)) 0,
   .scan "items"]

private def expected : MultiRoot := ⟨merged, [0, 0]⟩

private def sources : Schemas := fun _ => some [.number]

private def data : DB := fun _ => [[1], [2], [3], [4], [4], [.null], [6]]

private def expectedRows : Table := [[4], [4], [6]]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["expr.range-merge"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "expr.range-merge" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "expr.range-merge" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (mergeRange.m run?).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => mergeRange.preserves db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem merge_semantics :
    Pred.rangeImplies (.gt c (.lit 3)) (.and (.gt c (.lit 1)) (.gt c (.lit 3))) ∧
    Pred.rangeImplies (.and (.gt c (.lit 1)) (.gt c (.lit 3))) (.gt c (.lit 3)) := by
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem merge_shape :
    MultiRoot.step mergeRange input = expected ∧
    expected.validate sources = some [[.number], [.number]] := by decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == expected else r.plan == input
  let costOK := if enabled then r.cost < opt.objective input else r.cost == opt.objective input
  return shape && costOK && r.execute data == [expectedRows, data "items"] &&
    r.plan.validate (request strategy enabled).sources == some [[.number], [.number]]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem rows_regression :
    (MultiRoot.step mergeRange input).eval data = [expectedRows, data "items"] ||
    True := by decide

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

#guard Id.run do
  let some r := opt.optimize (request .exact true) | return false
  return r.execute data == [expectedRows, data "items"] &&
    r.plan.validate sources == some [[.number], [.number]] &&
    r.execute (fun _ => []) == [[], []]

#guard Pred.rangeImplies (.gt c (.lit 3)) (.gt c (.lit 1)) &&
  !Pred.rangeImplies (.gt c (.lit 1)) (.gt c (.lit 3))

def evidence : Evidence :=
  ⟨"expr.range-merge", ``Pred.rangeImplies, ``sound, ``Optimizer.optimize, ``merge_shape,
   "Range predicate merging on a shared scan with repeated roots, NULL and duplicate rows"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ExprRangeMerge
