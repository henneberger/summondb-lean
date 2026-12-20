import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

/-!
# `expr.transitive-pred`: transitive equality chains and equivalence classes

-- GAP: no production rule carries the catalog id `expr.transitive-pred`.
-- `standardRegistry.rules` contains no rule with that id, so there is no registered
-- implementation to isolate and no `Evidence` entry for this topic. The closest real
-- primitives are tested directly below:
--   * `Pred.eqClosure` / `Pred.eqClosure_sound`  (bounded transitive equality closure)
--   * `Pred.impliedEqs`                          (symmetric equality seeds)
--   * `Pred.normalizeFilter`                     (the `scalar.normalize` rule body, which
--     performs the actual equivalence-class propagation via `Pred.propagateAround`)
-/

namespace SummonDB.Tests.Coverage.ExprTransitivePred
open DAG Verification

private def c0 : Expr := .col 0
private def c1 : Expr := .col 1
private def c2 : Expr := .col 2

/-- `a = b ∧ b = 5`: the equivalence class `{col 0, col 1, 5}`. -/
private def chain : Pred := .and (.eq c0 c1) (.eq c1 (.lit 5))

/-- `a = b ∧ b = c`: a pure column equivalence class. -/
private def eqClass : Pred := .and (.eq c0 c1) (.eq c1 c2)

/-- `a = b ∧ b > 10`: an ordering fact that must propagate along the class. -/
private def orderChain : Pred := .and (.eq c0 c1) (.gt c1 (.lit 10))

/-! ## Reusable soundness of the closure primitive -/

/-- Every derived equality of `p.eqClosure` really holds on rows accepted by `p`.
This is the production guarantee behind adding the derived conjunct `a = 5` from
`a = b ∧ b = 5`. -/
private theorem closure_sound (p : Pred) (a b : Expr) (r : Row)
    (hmem : (a, b) ∈ p.eqClosure) (ht : test p r = true) : a.eval r = b.eval r :=
  Pred.eqClosure_sound p 4 r a b hmem ht

/-- The closure reaches the derived equality `a = 5` from `a = b ∧ b = 5`. -/
theorem transitive_closure_derives (a b : Expr) (v : Cell) :
    ((.and (.eq (.col 0) (.col 1)) (.eq (.col 1) (.lit 5)) : Pred).eqClosure).contains
      (.col 0, .lit 5) = true := by decide

/-! ## Positive boundary: equivalence classes are discovered -/

-- `{col 0, col 1, 5}`: both directions of the derived literal equality are present.
#guard chain.eqClosure.contains (c0, .lit 5) == true
#guard chain.eqClosure.contains (.lit 5, c0) == true
#guard chain.eqClosure.contains (c1, .lit 5) == true
#guard chain.eqClosure.contains (c0, c1) == true

-- `a = b ∧ b = c` derives the extra edge `a = c` (and its symmetric partner).
#guard eqClass.eqClosure.contains (c0, c2) == true
#guard eqClass.eqClosure.contains (c2, c0) == true

-- `orderChain` records the equality edge `a = b` in `eqClosure`; `implies` does not propagate `b > 10` to `a > 10`.
#guard orderChain.eqClosure.contains (c0, c1) == true
#guard orderChain.implies (.gt c0 (.lit 10)) == false

/-! ## The real optimization: `Pred.normalizeFilter` propagates the class -/

-- The derived conjunct `a = 5` is introduced by the production normalizer,
-- and the now-redundant `a = b` edge is simplified away.
#guard Pred.normalizeFilter chain == .and (.eq c1 (.lit 5)) (.eq c0 (.lit 5))
#guard (Pred.normalizeFilter chain).conjuncts.contains (.eq c0 (.lit 5)) == true
#guard (Pred.normalizeFilter chain).conjuncts.length == 2

/-! ## Negative boundary: no class, no propagation -/

-- `a = 5` alone does not relate distinct columns, so nothing is added.
#guard (Pred.normalizeFilter (.eq c0 (.lit 5))).conjuncts.length == 1
#guard (Pred.normalizeFilter (.eq c0 (.lit 5))).conjuncts.contains (.eq c0 (.lit 5)) == true

-- An unrelated column is not dragged into the class.
#guard (Pred.normalizeFilter (.and (.eq c0 (.lit 5)) (.eq c2 (.lit 3)))).conjuncts.contains
    (.eq c0 (.lit 3)) == false

-- A strict inequality is never turned into an equality.
#guard (Pred.normalizeFilter orderChain).conjuncts.contains (.eq c0 (.lit 10)) == false

-- Without an equality edge, `a > b` gives no closure membership for `a = b`.
#guard (Pred.gt c0 c1).eqClosure.contains (c0, c1) == false
#guard (Pred.gt c0 c1).eqClosure.contains (c0, c0) == false

-- Contradictory class: `a = b ∧ b = 5 ∧ a = 7` collapses the whole filter.
private def conflictChain : Pred :=
  .and (.eq c0 c1) (.and (.eq c1 (.lit 5)) (.eq c0 (.lit 7)))
#guard Pred.normalizeFilter conflictChain == .const false

/-! ## Runtime semantics: equivalence classes over NULLs and duplicates -/

private def data : DB := fun _ => [[1, 1], [.null, .null], [5, 5], [5, 5], [7, 5]]

-- Rows accepted by `a = b ∧ b = 5` keep only the rows where the class holds on
-- non-NULL values; NULL rows are UNKNOWN and rejected.
#guard (data "t" |>.filter (fun r => test chain r)) == [[5, 5], [5, 5]]

private def graph : Graph := [.filter chain 0, .scan "t"]
private def sources : Schemas := fun _ => some [.number, .number]
private def roots : MultiRoot := ⟨graph, [0, 1, 0]⟩

-- Filtering the normalized predicate yields the same rows as the original.
#guard (roots.eval data) ==
    [[[5, 5], [5, 5]], data "t", [[5, 5], [5, 5]]]
#guard (MultiRoot.step scalarNormalize roots).eval data = roots.eval data

/-- A full equivalence-class substitution is sound on every row: the derived conjunct
`a = 5` added by the normalizer is implied by the original filter. -/
private theorem normalize_chain_preserves (r : Row) :
    test (Pred.normalizeFilter chain) r = test chain r :=
  Pred.normalizeFilter_test chain r

private theorem normalize_conflict_always_rejected (r : Row) :
    test conflictChain r = false :=
  Pred.unsatisfiable_sound conflictChain (by decide) r

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem regression :
    Pred.normalizeFilter chain =
      .and (.eq c1 (.lit 5)) (.eq c0 (.lit 5)) ∧
    Pred.normalizeFilter conflictChain = .const false ∧
    (Pred.normalizeFilter chain).conjuncts.contains (.eq c0 (.lit 5)) = true ∧
    Pred.normalizeFilter (.eq c0 (.lit 5)) = .eq c0 (.lit 5) ∧
    (roots.eval data) =
      [[[5, 5], [5, 5]], data "t", [[5, 5], [5, 5]]] := by
  refine ⟨by native_decide, by decide, by native_decide, by native_decide, by decide⟩

end SummonDB.Tests.Coverage.ExprTransitivePred
