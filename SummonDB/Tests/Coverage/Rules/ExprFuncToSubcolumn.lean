import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.ExprFuncToSubcolumn
open DAG Verification

/-!
Scope: `expr.func-to-subcolumn` (function-to-subcolumn rewrite).

-- GAP: production registers no rule named `expr.func-to-subcolumn`, and no
-- `funcToSubcolumn` / subcolumn-reference primitive exists in
-- `SummonDB.Rules.*` / `SummonDB.Storage.*`. There is therefore no
-- function-to-subcolumn rewrite to register evidence for, and no `Evidence`
-- is emitted for this topic.

This module instead pins the closest real production primitive that exercises
the same *shape* of reasoning — a certified rewrite that inspects a column's
structural metadata (`IS NULL`) and replaces the expression, avoiding evaluation
of the underlying payload — namely the registered rule
`scalar.nonnull-simplify` (`DAG.nonNullSimplifyRule`), whose `Pred.simplifyNonNull`
eliminates `IS NULL e` to `FALSE` once `e` is certified non-null.

The rule is exercised through the real `Optimizer.optimize` pipeline with the
production registry, isolating the actual registered rule by disabling its
production ID for the control case. The nullable control proves the rule's
guard is real: without an upstream non-null certificate the rewrite is inert.
-/

private def ruleId : String := "scalar.nonnull-simplify"

private def rules := standardRegistry.rules.filter (·.id == ruleId)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number]

/-- Rewrite source: a non-null-certifying filter (`col 0 > 0`) feeds a downstream
`IS NULL` test on the same column, so the metadata test is eliminated to FALSE. -/
private def input : MultiRoot :=
  ⟨[.filter (.and (.isNull (.col 0)) (.gt (.col 0) (.lit 0))) 0,
    .filter (.gt (.col 0) (.lit 0)) 0,
    .scan "events"], [0, 1, 0]⟩

/-- Expected physical rewrite shape: the `IS NULL` structural-metadata test is
gone and only the real value predicate survives. Roots and duplicates preserved. -/
private def expected : MultiRoot :=
  ⟨[.filter (.const false) 0,
    .filter (.gt (.col 0) (.lit 0)) 0,
    .scan "events"], [0, 1, 0]⟩

/-- Negative control: no upstream non-null certificate, so `IS NULL` is kept. -/
private def nullableInput : MultiRoot :=
  ⟨[.filter (.and (.isNull (.col 0)) (.gt (.col 0) (.lit 0))) 0, .scan "events"], [0, 0]⟩

/-- Independent expected output: rows with `col 0 > 0` (NULLs and 0 drop out). -/
private def data : DB := fun name =>
  if name == "events" then [[1], [.null], [4], [4], [5], [.num 0]] else []

private def expectedRows : Table := [[1], [4], [4], [5]]

private def request (strategy : Strategy) (enabled : Bool) (plan : MultiRoot := input) :
    OptimizationRequest :=
  { plan := plan, sources, strategy,
    disabled := if enabled then [] else [ruleId] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : ruleId ∈ standardRegistry.rules.map (·.id) := by decide

/-- Semantics of the production rewrite: the production rule is registered, the
pass it installs preserves evaluated rows for every database, and typed execution
of the optimized plan agrees with direct evaluation of the original plan, with
schemas unchanged. -/
theorem sound :
    ruleId ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (nonNullSimplify.run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => nonNullSimplify.preserves db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-- The metadata-decomposing step itself: with `col 0` certified non-null the
`IS NULL` test collapses to `FALSE`; without the certificate it is left alone. -/
theorem substitution :
    (Pred.isNull (.col 0)).simplifyNonNull [0] = .const false ∧
    (Pred.isNull (.col 0)).simplifyNonNull [] = .isNull (.col 0) ∧
    exprNonNull [0] (.col 0) = true ∧
    exprNonNull [1] (.col 0) = false := by decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
/-- Concrete regression: the production optimizer selects the pinned rewrite
shape and schema, executes to independently computed rows, and leaves the plan
untouched when the production rule ID is disabled. -/
theorem regression :
    MultiRoot.step nonNullSimplify input = expected ∧
    expected.validate sources = some [[.number], [.number], [.number]] ∧
    expected.eval data = [[], expectedRows, []] ∧
    MultiRoot.step nonNullSimplify nullableInput = nullableInput := by decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let plan := if enabled then expected else input
  let baseline := opt.objective input
  let shapeOK := r.plan == plan
  let costOK := if enabled then r.cost <= baseline else r.cost == baseline
  let rowsOK := r.execute data == [[], expectedRows, []]
  let schemaOK := r.plan.validate sources == some [[.number], [.number], [.number]]
  return shapeOK && costOK && rowsOK && schemaOK

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/- Near misses through the real optimizer: the nullable control keeps `IS NULL`,
the idempotent case re-runs on already-simplified input, empty data yields empty
tables, and NULL-only data yields no surviving rows. -/
#guard Id.run do
  let q : OptimizationRequest :=
    { plan := nullableInput, sources, strategy := .exact, disabled := [] }
  let some r := opt.optimize q | return false
  return r.plan == nullableInput && r.cost == opt.objective nullableInput &&
    r.execute data == [[], []]

#guard Id.run do
  let q : OptimizationRequest :=
    { plan := expected, sources, strategy := .exact, disabled := [] }
  let some r := opt.optimize q | return false
  return r.plan == expected && r.execute data == [[], expectedRows, []]

#guard Id.run do
  let empty : DB := fun _ => []
  let q : OptimizationRequest := { plan := input, sources, strategy := .exact, disabled := [] }
  let some r := opt.optimize q | return false
  return r.execute empty == [[], [], []]

#guard Id.run do
  let onlyNulls : DB := fun name =>
    if name == "events" then [[.null], [.null], [.null]] else []
  let q : OptimizationRequest := { plan := input, sources, strategy := .exact, disabled := [] }
  let some r := opt.optimize q | return false
  return r.execute onlyNulls == [[], [], []]

end SummonDB.Tests.Coverage.ExprFuncToSubcolumn
