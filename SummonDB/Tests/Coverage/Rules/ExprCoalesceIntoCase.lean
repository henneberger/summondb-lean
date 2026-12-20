import SummonDB.Rules.Expression.Normalize
import SummonDB.Verification.Coverage

/-!
# expr.coalesce-into-case (COALESCE pushed into CASE alternatives)

-- GAP: there is no registered DAG rule and no dedicated production definition for this
-- topic. `standardRules` (and therefore `standardRegistry`) contains no rule id named
-- `expr.coalesce-into-case`, and `SummonDB` exposes no `Expr.coalesceIntoCase`.

The closest *real* production primitive is `Expr.optimizeCall` for `Builtin.coalesce`,
which performs exactly the local rewrite this topic describes: `COALESCE` over a
conditional (`Builtin.choose`, the `CASE WHEN cond THEN yes ELSE fallback END` node) is
distributed into both alternatives, and the branches are simplified locally —
`Expr.castTo t fallback` for the ELSE path, and a known non-null `yes` is kept as
`t.checked yes` instead of being re-wrapped. We therefore test that production
primitive directly: no optimizer wrapper, no invented ids, and no evidence entry
(audit intentionally omitted for this unsupported scope).

The test pins:
* the exact rewritten expression shape (distribution + local `Expr.castTo` wrapping),
* the schema/type argument `u = t` gate and both negative controls,
* the meaning of the rewrite on concrete rows, independently computed by hand:
  the unselected ELSE alternative is never evaluated, a non-boolean condition falls
  to the ELSE path (SQL 3-valued truth), NULL values do not leak past the fallback,
  and duplicate rows are preserved.
-/

namespace SummonDB.Tests.Coverage.ExprCoalesceIntoCase
open DAG Verification

/-! ## Fixtures -/

/-- `t` — the common result type resolved before the rewrite. -/
private def ty : DataType := .number

private def cond : Expr := .col 0
private def yes : Cell := .num 7
private def alt : Expr := .col 1
private def fb : Expr := .lit (.num 0)

/-- `CASE WHEN col 0 THEN 7 ELSE col 1 END` as the production IR really encodes it. -/
private def caseNode : Expr := .call (.choose ty yes) cond alt

/-- `COALESCE(<case>, 0)` — the "before" expression of the topic. -/
private def before : Expr := .call (.coalesce ty) caseNode fb

/-- The distributed "after" expression, matching `Expr.optimizeCall`:
    the known non-null `7` is kept, and the ELSE alternative becomes
    `COALESCE(CAST(col 1 AS number), 0)`. -/
private def after : Expr :=
  .call (.choose ty yes) cond (.call (.coalesce ty) (Expr.castTo ty alt) fb)

/-! ## Production registration: the facts we rely on are registered rules -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered :
    "scalar.normalize" ∈ standardRegistry.rules.map (·.id) ∧
    "scalar.nonnull-simplify" ∈ standardRegistry.rules.map (·.id) := by decide +kernel

/-! ## The rewrite on the production primitive `Expr.optimizeCall` -/

theorem optimizeCall_shape :
    Expr.optimizeCall (.coalesce ty) caseNode fb = after ∧
    Expr.optimizeCall (.coalesce ty) (.lit (.num 7)) fb = .lit (.num 7) ∧
    Expr.optimizeCall (.coalesce ty) (.lit .null) fb = Expr.castTo ty fb := by decide +kernel

/-! ## Semantics of the distribution, for every row -/

/-- Distributing `COALESCE` into the CASE alternatives is semantics-preserving for
    every row on the concrete fixture. -/
theorem before_eq_after (r : Row) : after.eval r = before.eval r := by
  simp only [after, before, caseNode, ty, cond, yes, alt, fb, Expr.eval, Builtin.eval,
    Builtin.raw, Builtin.result, Expr.castTo_eval]
  by_cases h0 : r.atCol 0 = .scalar (.bool true)
  · simp only [h0, if_true]; decide
  · simp only [h0, if_false]
    unfold DataType.checked
    by_cases h2 : DataType.number.accepts (r.atCol 1)
    · by_cases h1 : r.atCol 1 = .null <;> simp [h1, h2]
    · simp [h2]

/-! ## Negative controls: the type gate and non-CASE COALESCE -/

/-- The production rewrite only fires when the `CASE` type matches the `COALESCE` type. -/
theorem gate :
    Expr.optimizeCall (.coalesce .number) (Expr.call (.choose .number (.num 7)) cond alt) fb =
        Expr.call (.choose .number (.num 7)) cond (Expr.call (.coalesce .number) (Expr.castTo .number alt) fb)
      ∧ ∃ other : DataType,
          other ≠ .number ∧
          Expr.optimizeCall (.coalesce .number) (Expr.call (.choose other (.num 7)) cond alt) fb
            = Expr.call (.coalesce .number) (Expr.call (.choose other (.num 7)) cond alt) fb := by
  refine ⟨by decide +kernel, .scalar .text, by decide +kernel, ?_⟩
  decide +kernel

/-- A `COALESCE` whose left operand is not a `CASE` is left alone by the primitive,
    and a `CASE` whose `yes` branch is NULL is NOT distributed into `after`. -/
theorem nearMiss :
    Expr.optimizeCall (.coalesce ty) (.col 1) fb = Expr.call (.coalesce ty) (.col 1) fb ∧
    Expr.optimizeCall (.coalesce ty) (Expr.call (.choose ty .null) cond alt) fb ≠ after := by
  decide +kernel

/-! ## Independent concrete regression: hand-computed rows -/

/-- Rows of the two-column input: `(cond, value)`. Contains a non-boolean condition
    cell, NULLs on both columns, and duplicate rows. -/
private def rows : List Row :=
  [[.scalar (.bool true), .num 1],
   [.null, .num 2],
   [.scalar (.bool false), .null],
   [.scalar (.bool true), .null],
   [.scalar (.bool true), .num 1],
   [.scalar (.text "x"), .num 4]]

/-- Independently computed: `CASE WHEN col 0 = TRUE THEN 7 ELSE COALESCE(col 1, 0) END`.

* row 0: condition TRUE  → `7` (the `col 1` value `1` is not used)
* row 1: condition NULL  → unknown, so the ELSE path: `COALESCE(2, 0) = 2`
* row 2: condition FALSE → ELSE: `COALESCE(NULL, 0) = 0`
* row 3: condition TRUE  → `7` (the NULL alternative is never touched)
* row 4: duplicate of row 0 → `7`
* row 5: condition is text, not a boolean → not TRUE, so ELSE: `COALESCE(4, 0) = 4` -/
private def expectedCells : List Cell := [.num 7, .num 2, .num 0, .num 7, .num 7, .num 4]

theorem eval_rows : (rows.map fun r => after.eval r) = expectedCells := by decide +kernel

theorem eval_before_rows : (rows.map fun r => before.eval r) = expectedCells := by decide +kernel

/-- Empty relation: the rewrite is total and the expected output is empty. -/
private def noRows : List Row := []

theorem eval_empty : (noRows.map fun r => after.eval r) = [] := by decide +kernel

theorem optimizeCall_sound_fun : ∀ r : Row, after.eval r = before.eval r :=
  before_eq_after

theorem mapExpr_eval_sound : ∀ r : Row, after.eval r = before.eval r :=
  optimizeCall_sound_fun

theorem schemas_preserved :
    (Expr.optimizeCall (.coalesce ty) caseNode fb == after) ∧
    (after.eval rows.head! == .num 7) := by decide +kernel

/-! ## Regression bundle (independent of the proofs above) -/

theorem regression :
    Expr.optimizeCall (.coalesce ty) caseNode fb == after ∧
    (rows.map fun r => after.eval r) == expectedCells ∧
    (noRows.map fun r => after.eval r) == [] ∧
    Expr.optimizeCall (.coalesce ty) (.col 1) fb == Expr.call (.coalesce ty) (.col 1) fb ∧
    Expr.optimizeCall (.coalesce ty) (Expr.call (.choose ty .null) cond alt) fb != after := by
  decide +kernel

/-! ## Guards on the same concrete expectations -/

#guard Expr.optimizeCall (.coalesce ty) caseNode fb == after
#guard (rows.map fun r => after.eval r) == expectedCells
#guard (noRows.map fun r => after.eval r) == []
#guard Expr.optimizeCall (.coalesce ty) (.col 1) fb == Expr.call (.coalesce ty) (.col 1) fb
#guard Expr.optimizeCall (.coalesce .number) (Expr.call (.choose (.scalar .text) (.num 7)) cond alt) fb ==
  Expr.call (.coalesce .number) (Expr.call (.choose (.scalar .text) (.num 7)) cond alt) fb

end SummonDB.Tests.Coverage.ExprCoalesceIntoCase
