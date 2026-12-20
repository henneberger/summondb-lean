import SummonDB.Stream.Serving
import SummonDB.Verification.Coverage

/-!
# `stream.same-param-eq-transitivity` — 3VL-exact same-parameter equality transitivity

The topic's production feature lives in `SummonDB.Stream.Serving`:

* `sameParam a b k r` (originally `CypherLean/Materialize/FlinkPlanOpt.lean::same_param_eq_transitivity`)
  proves that, row-wise and in full three-valued logic (NULLs included),
  `a = $k AND b = $k` has exactly the acceptance of `a = $k AND a = b`.
* `rewrite p` (`CypherLean/Materialize/Split.lean::inferSameParamEqualities`) is the executable
  matcher: two distinct columns equated to the **exact same literal** `k` are replaced by the
  implied join equality `a = b`, and it returns `none` when the right-hand literals differ.

`-- GAP:` no registered DAG `Rule` is offered for this rewrite in this repository
(`standardRegistry.rules` contains the stream family `stream.filter-fuse`,
`stream.calc-fuse`, `stream.exchange-elide`, `stream.calc-trivial`,
`stream.streamjoin-on-pushdown`, `stream.left-join-redundant-outer-on-elim`,
`stream.eq-class-neq-dedup`, `stream.join-state-prune`, `stream.const-anti-join-count`
— none of which is `stream.same-param-eq-transitivity`). Consequently there is **no**
registered rule ID, no `Evidence` entry, and no `Optimizer.optimize` plan assertion here;
those are unsupported scope. The test below is an executable contract test over the real
production predicate-rewrite primitive and its 3VL transitivity theorem, exercised on real
`DAG.Node` joins (`Node.exec`/`joinRows`) and on conforming `DB`s.
-/

namespace SummonDB.Tests.Coverage.StreamSameParamEqTransitivity

open DAG Verification Stream.Serving

/-! ## Production surface under test -/

/-- Distinct column expressions: `a` is column 0, `b` is column 1 (pinned by `decide` below). -/
private def aEx : Expr := .col 0
private def bEx : Expr := .col 1

/-- The same literal bind parameter `k`, and a *different* literal `j` (near miss). -/
private def kCell : Cell := Cell.num 7
private def jCell : Cell := Cell.num 5

/-- Before: `a = $k AND b = $k`. -/
private def before : Pred := .and (.eq aEx (.lit kCell)) (.eq bEx (.lit kCell))

/-- The topic's substitution: `a = $k AND a = b`. -/
private def after : Pred := .and (.eq aEx (.lit kCell)) (.eq aEx bEx)

/-- Same-parameter literal pair also with the columns swapped: still a match. -/
private def swappedBefore : Pred := .and (.eq bEx (.lit kCell)) (.eq aEx (.lit kCell))

/-- A left operand that is not a column equality to the same literal: no match. -/
private def unaryBefore : Pred := .and (.eq aEx (.lit kCell)) (.gt bEx (.lit kCell))

/-- Both operands column equalities but to *different* literals: no match. -/
private def diffLitBefore : Pred := .and (.eq aEx (.lit kCell)) (.eq bEx (.lit jCell))

/-- A column equality whose right side is a column, not a literal: no match. -/
private def colRhsBefore : Pred := .and (.eq aEx bEx) (.eq bEx aEx)

/-- Shared consumers of the join predicate: the rewritten predicate is used twice. -/
private def graphBefore : Graph :=
  [.join .inner before 1 2, .join .inner before 0 1, .scan "l", .scan "r"]

private def graphAfter : Graph :=
  [.join .inner after 1 2, .join .inner after 0 1, .scan "l", .scan "r"]

private def planBefore : MultiRoot := ⟨graphBefore, [0, 1, 0]⟩
private def planAfter : MultiRoot := ⟨graphAfter, [0, 1, 0]⟩

private def sources : Schemas := fun _ => some [.number, .number]

/-- NULLs on both sides, duplicates, and a true match for `k = 7`. -/
private def data : DB := fun name =>
  if name == "l" then [[7, 7], [7, 5], [.null, 7], [7, .null], [7, 7], [.null, .null]]
  else [[7, 7], [7, 5], [.null, 7], [7, .null], [7, 7], [.null, .null]]

/-! ## Regression: the production matcher, its theorem, and explicit expected tables -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- Independent concrete regression: the production matcher fires on the same-parameter
pair (both orders), refuses every near miss, the row-wise 3VL theorem holds on NULL and
duplicate rows, and the rewritten join has an explicitly computed expected table. -/
theorem regression :
    -- production matcher (same parameter) produces the substituted predicate
    (match rewrite before with
      | some q => q.val == after
      | none => false) = true ∧
    -- swapped column order still matches
    (match rewrite swappedBefore with
      | some q => q.val == .and (.eq bEx (.lit kCell)) (.eq bEx aEx)
      | none => false) = true ∧
    -- the literal must really be the same one: a different parameter does not match
    rewrite diffLitBefore = none ∧
    -- non-column / non-literal shapes are refused
    rewrite unaryBefore = none ∧
    rewrite colRhsBefore = none ∧
    -- 3VL transitivity is exact (acceptance), incl. NULL and duplicate rows
    (∀ r : Row, test before r = test after r) ∧
    -- rewritten join equals original join on `data` (NULLs, duplicates)
    joinRows .inner after (data "l") (data "r") =
      joinRows .inner before (data "l") (data "r") ∧
    -- explicit row count for the rewritten join (2 matching rows in `l` × 6 rows in `r`)
    (joinRows .inner after (data "l") (data "r")).length = 12 ∧
    -- multi-root DAG evaluates identically under the substitution
    planBefore.eval data = planAfter.eval data := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, by decide +kernel, by decide +kernel,
    by decide +kernel⟩
  intro r
  exact sameParam aEx bEx kCell r

/-- The 3VL-exact transitivity theorem, stated for the concrete fixture: `a = $k ∧ b = $k`
    accepts exactly the rows accepted by `a = $k ∧ a = b`, so no non-NULL row is lost and
    no NULL row becomes accepted. This is the independent `sound`-shaped theorem for the
    matcher's `rewrite` certificate. -/
theorem rewrite_certificate_sound :
    ∀ r : Row, test before r = test after r :=
  fun r => sameParam aEx bEx kCell r

/-- The matcher's certificate is usable: `rewrite before` returns `some q` whose proof
    establishes `∀ r, test q.val r = test before r`. -/
theorem rewrite_certificate_exists :
    ∃ q : {q : Pred // ∀ r, test q r = test before r},
      rewrite before = some q ∧ q.val = after := by
  refine ⟨⟨after, fun r => (sameParam aEx bEx kCell r).symm⟩, ?_, rfl⟩
  decide +kernel

/-- Boundary: the same-parameter predicate rejects every NULL row (3VL UNKNOWN → filtered),
    so the substitution cannot resurrect a NULL match. -/
theorem null_boundary_rejected :
    test before [.null, 7] = false ∧ test after [.null, 7] = false ∧
    test before [7, .null] = false ∧ test after [7, .null] = false ∧
    test before [.null, .null] = false ∧ test after [.null, .null] = false := by
  decide +kernel

/-- Boundary: a conforming row where both columns hold the parameter is accepted by both
    forms, and a row equating the parameter on one side only is accepted by neither. -/
theorem positive_boundary_accepted :
    test before [7, 7] = true ∧ test after [7, 7] = true ∧
    test before [7, 5] = false ∧ test after [7, 5] = false := by
  decide +kernel

#guard rewrite before != none
#guard rewrite diffLitBefore == none
#guard rewrite unaryBefore == none
#guard rewrite colRhsBefore == none
#guard rewrite (.and (.eq aEx (.lit kCell)) (.eq aEx bEx)) == none

-- Both roots of the shared-consumer graph evaluate identically under the substitution.
#guard planBefore.eval data == planAfter.eval data

-- The rewritten graph validates against the two-column source schema.
#guard planAfter.validate sources == some
  [[.number, .number, .number, .number], [.number, .number, .number, .number],
   [.number, .number, .number, .number]]

end SummonDB.Tests.Coverage.StreamSameParamEqTransitivity
