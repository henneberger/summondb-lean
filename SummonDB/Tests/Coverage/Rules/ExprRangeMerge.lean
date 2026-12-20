import SummonDB.Optimizer
import SummonDB.Rules.Predicate.Implication
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.ExprRangeMerge
open DAG Verification

/-!
# expr.range-merge — no dedicated production rule exists

-- GAP: there is no registered rule with id `expr.range-merge` (and no predicate-level rewrite
-- that replaces `x > 1 AND x > 3` by the stronger `x > 3` inside a `.filter` node). The
-- production machinery that this topic describes is the certified range-implication primitive
-- `Pred.rangeImplies` / `Pred.conjunctImplies` in `SummonDB.Rules.Predicate.Range` /
-- `Implication.lean`, which is what `Pred.dropRedundant` uses to discard weaker conjuncts.
-- `Pred.reduceFilter` (registered as `scalar.normalize`) never rewrites the *condition* of a
-- `.filter` node — it only visits its scalar expressions — so no optimizer-level plan shape
-- change is claimable here. We therefore test the real primitive directly and register no
-- `Evidence`.
-/

/-! ## 1. The production primitive: certified range implication -/

private def c : Expr := .col 0

/-- `x > 1 AND x > 3` implies the stronger bound `x > 3`, but not conversely. -/
theorem range_implication_directions :
    Pred.conjunctImplies (.gt c (.lit 1)) (.gt c (.lit 3)) = false ∧
    Pred.conjunctImplies (.gt c (.lit 3)) (.gt c (.lit 1)) = true ∧
    Pred.conjunctImplies (.gt c (.lit 3)) (.gt c (.lit 3)) = true ∧
    Pred.conjunctImplies (.gt c (.lit 1)) (.gt (.col 1) (.lit 1)) = false := by
  decide

/-- Dropping the redundant conjunct is sound: the reduced conjunction accepts exactly the same
rows, and the dropped `x > 1` is entailed by the surviving `x > 3`. -/
theorem range_conjunct_redundant_sound :
    (∀ (r : Row),
      test (Pred.ofConjuncts (Pred.dropRedundant [] [.gt c (.lit 3), .gt c (.lit 1)])) r =
        test (Pred.and (.gt c (.lit 1)) (.gt c (.lit 3))) r) ∧
    (∀ (r : Row), test (.gt c (.lit 3)) r = true → test (.gt c (.lit 1)) r = true) := by
  refine ⟨fun r => ?_, fun r h => ?_⟩
  · rw [Pred.test_ofConjuncts, Pred.dropRedundant_test]
    simp only [List.all_cons, List.all_nil, Bool.true_and, Bool.and_true, test_and]
    rw [Bool.and_comm]
  · exact Pred.conjunctImplies_sound (.gt c (.lit 3)) (.gt c (.lit 1)) r
      range_implication_directions.2.1 h

/-- The exact reduced conjunct list for the topic example
(`x > 1 AND x > 3 → x > 3`), preserving order of survivors. -/
theorem range_merge_shape :
    Pred.dropRedundant [] [.gt c (.lit 3), .gt c (.lit 1)] = [.gt c (.lit 3)] ∧
    Pred.ofConjuncts (Pred.dropRedundant [] [.gt c (.lit 3), .gt c (.lit 1)]) =
      .gt c (.lit 3) := by
  decide

/-- `dropRedundant` is idempotent on the merged shape. -/
theorem range_merge_idempotent :
    Pred.dropRedundant [] [.gt c (.lit 3), .gt c (.lit 1), .gt c (.lit 3)] =
      [.gt c (.lit 3)] := by
  decide

/-! ## 2. Independent row-level regression on explicit data -/

private def data : Table := [[1], [2], [3], [4], [4], [.null], [6]]

private def mergedPred : Pred := .gt c (.lit 3)

private def originalPred : Pred := .and (.gt c (.lit 1)) (.gt c (.lit 3))

private def rowsOf (p : Pred) (t : Table) : Table :=
  t.filter fun r => test p r

/-- Independent expectation: only 4, 4 and 6 satisfy `x > 3`; NULL and the 1/2/3 rows are
rejected by both the original conjunction and the merged predicate. -/
private def expectedRows : Table := [[4], [4], [6]]

#guard rowsOf mergedPred data = expectedRows
#guard rowsOf originalPred data = expectedRows
#guard rowsOf (.gt c (.lit 1)) data = [[2], [3], [4], [4], [6]]
#guard rowsOf (.const false) data = []
#guard rowsOf mergedPred [] = []

/-- The reduced conjunction and the original conjunction select identical rows on this data,
and the merged predicate is strictly stronger than either conjunct alone. -/
theorem range_rows_regression :
    rowsOf (Pred.ofConjuncts (Pred.dropRedundant [] [.gt c (.lit 3), .gt c (.lit 1)])) data =
      expectedRows ∧
    rowsOf originalPred data = expectedRows ∧
    rowsOf (.gt c (.lit 1)) data ≠ expectedRows ∧
    rowsOf mergedPred [] = [] := by
  decide

/-! ## 3. Production optimizer path: `scalar.normalize` is the only real registered rule here -/

private def rules := normalizationRules.filter (·.id == "scalar.normalize")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 50, selectivity := fun _ => 200 },
    registry := (Registry.create rules).get (by decide) }

private def input : MultiRoot :=
  ⟨[.filter originalPred 0, .scan "items"], [0, 0]⟩

private def sources : Schemas := fun _ => some [.number]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["scalar.normalize"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "scalar.normalize" ∈ standardRegistry.rules.map (·.id) := by decide

/-- `scalar.normalize` is sound but deliberately does *not* merge the range conjuncts: the
filter condition is unchanged (see the GAP note above). -/
theorem scalar_normalize_sound :
    "scalar.normalize" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (scalarNormalize.run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources = input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => scalarNormalize.preserves db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

private def db : DB := fun _ => data

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == MultiRoot.step scalarNormalize input else r.plan == input
  let costOK := r.cost == opt.objective r.plan
  return shape && costOK && r.execute db == [expectedRows, expectedRows] &&
    r.plan.validate (request strategy enabled).sources == some [[.number], [.number]]

#guard MultiRoot.step scalarNormalize input != input
#guard input.validate (request .exact true).sources == some [[.number], [.number]]

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

#guard Id.run do
  let some r := opt.optimize (request .exact true) | return false
  return r.execute (fun _ => []) == [[], []]

end SummonDB.Tests.Coverage.ExprRangeMerge
