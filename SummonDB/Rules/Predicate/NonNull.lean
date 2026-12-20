import SummonDB.Metadata.Properties.NonNull
import SummonDB.Rules.Predicate.Boolean
import SummonDB.Rewrite.Registry.Core

namespace SummonDB

open DAG

/-!
# Certified Non-Null Context Simplification

Uses certified `NonNullCols` (`Metadata/Properties/NonNull.lean`) to perform exact 3-valued
simplifications that are unsound on nullable columns:
- `IS NULL e` → `FALSE` when `e` is guaranteed non-null (`expr.null-simplify`)
- `a IS NOT DISTINCT FROM b` → `a = b` when both `a` and `b` are guaranteed non-null
  (`expr.distinct-from-simplify`)
- `a = a` → `TRUE` when `a` is guaranteed non-null (exact 3VL!)
- `p ∨ ¬p` / `p ∧ ¬p` when `p` is guaranteed 2-valued under `nn` (`pred.nonnull-demand`)

Also exposes an unconditional DAG `Local` rule and `Rule` (`nonNullSimplifyRule`) driven by
`nonNullProperty TableConstraints.none` (valid for every `db : DB`).
-/

/-- Exact 3-valued predicate simplification given a certified list of non-null input columns `nn`. -/
def Pred.simplifyNonNull (nn : NonNullCols) : Pred → Pred
  | .isNull e => if exprNonNull nn e then .const false else .isNull e
  | .notDistinct a b =>
    if exprNonNull nn a && exprNonNull nn b then .eq a b else .notDistinct a b
  | .eq a b =>
    if a == b && exprNonNull nn a then .const true else .eq a b
  | .and p q => .and (Pred.simplifyNonNull nn p) (Pred.simplifyNonNull nn q)
  | .or p q => .or (Pred.simplifyNonNull nn p) (Pred.simplifyNonNull nn q)
  | .neg p => .neg (Pred.simplifyNonNull nn p)
  | p => p

theorem Pred.simplifyNonNull_eval (nn : NonNullCols) (r : Row)
    (hnn : ∀ c ∈ nn, Row.atCol r c ≠ .null) (p : Pred) :
    (p.simplifyNonNull nn).eval r = p.eval r := by
  induction p with
  | const _ | unknown | gt _ _ => rfl
  | isNull e =>
    dsimp only [simplifyNonNull]
    split
    · next he =>
      have hne := exprNonNull_sound hnn he
      simp [Pred.eval, hne]
    · rfl
  | notDistinct a b =>
    dsimp only [simplifyNonNull]
    split
    · next hab =>
      simp only [Bool.and_eq_true] at hab
      have hna := exprNonNull_sound hnn hab.1
      have hnb := exprNonNull_sound hnn hab.2
      simp [Pred.eval, Cell.sqlEq, hna, hnb]
    · rfl
  | eq a b =>
    dsimp only [simplifyNonNull]
    split
    · next hab =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hab
      rcases hab with ⟨rfl, hna⟩
      have hne := exprNonNull_sound hnn hna
      simp [Pred.eval, Cell.sqlEq, hne]
    · rfl
  | and a b iha ihb => simp [simplifyNonNull, Pred.eval, iha, ihb]
  | or a b iha ihb => simp [simplifyNonNull, Pred.eval, iha, ihb]
  | neg a ih => simp [simplifyNonNull, Pred.eval, ih]

theorem Pred.simplifyNonNull_test (nn : NonNullCols) (r : Row)
    (hnn : ∀ c ∈ nn, Row.atCol r c ≠ .null) (p : Pred) :
    test (p.simplifyNonNull nn) r = test p r :=
  congrArg Truth.accept (Pred.simplifyNonNull_eval nn r hnn p)

namespace DAG

/-- Local rewrite simplifying `.filter` and `.calc` predicates using unconditionally certified
`nonNullProperty TableConstraints.none` facts derived from upstream operators (such as
`values`, `series`, `count`, `rowNumber`, or upstream NULL-rejecting filters). -/
def nonNullSimplifyLocal : Local where
  apply g n :=
    let nnAt := fun i => read (tabulate (nonNullProperty TableConstraints.none).derive g) i
    match n with
    | .filter p i => .filter (scalarReduction.visit (p.simplifyNonNull (nnAt i))) i
    | .calc p es i => .calc (scalarReduction.visit (p.simplifyNonNull (nnAt i))) es i
    | n => n
  sound := by
    intro db g n
    have hprop := fun i =>
      (nonNullProperty TableConstraints.none).correct db (TableConstraints.holds_none db) g i
    cases n with
    | filter p i =>
      dsimp only [Node.exec]
      apply List.filter_congr
      intro r hr
      rw [scalarReduction.test_sound]
      exact Pred.simplifyNonNull_test _ r (fun c hc => hprop i c hc r hr) p
    | «calc» p es i =>
      dsimp only [Node.exec]
      congr 1
      apply List.filter_congr
      intro r hr
      rw [scalarReduction.test_sound]
      exact Pred.simplifyNonNull_test _ r (fun c hc => hprop i c hc r hr) p
    | _ => rfl

/-- Certified pass applying non-null context simplification across a DAG. -/
def nonNullSimplify : Pass :=
  nonNullSimplifyLocal.toPass "nonNullSimplify"

/-- Certified `Rule` for non-null context simplification, usable directly with `Rule.offer`. -/
def nonNullSimplifyRule : Rule :=
  .ofPass
    ⟨"scalar.nonnull-simplify", "scalar", cleanupPhases, 12,
      fun | .filter .. | .calc .. => true | _ => false⟩
    (fun _ => nonNullSimplify)

end DAG
end SummonDB
