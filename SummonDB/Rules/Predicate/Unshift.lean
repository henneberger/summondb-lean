import SummonDB.Semantics.Predicates

namespace SummonDB

def exprUnshiftCols (w : Nat) : Expr → Option Expr
  | .lit v => some (.lit v)
  | .col i => if w ≤ i then some (.col (i - w)) else none
  | .abs x => match exprUnshiftCols w x with
    | some x' => some (.abs x')
    | none => none
  | .add a b => match exprUnshiftCols w a, exprUnshiftCols w b with
    | some a', some b' => some (.add a' b')
    | _, _ => none
  | .call builtin a b => match exprUnshiftCols w a, exprUnshiftCols w b with
    | some a', some b' => some (.call builtin a' b')
    | _, _ => none
  | .mul a b => match exprUnshiftCols w a, exprUnshiftCols w b with
    | some a', some b' => some (.mul a' b')
    | _, _ => none

def predUnshiftCols (w : Nat) : Pred → Option Pred
  | .const b => some (.const b)
  | .unknown => some .unknown
  | .isNull a => match exprUnshiftCols w a with
    | some a' => some (.isNull a')
    | none => none
  | .notDistinct a b => match exprUnshiftCols w a, exprUnshiftCols w b with
    | some a', some b' => some (.notDistinct a' b')
    | _, _ => none
  | .gt a b => match exprUnshiftCols w a, exprUnshiftCols w b with
    | some a', some b' => some (.gt a' b')
    | _, _ => none
  | .eq a b => match exprUnshiftCols w a, exprUnshiftCols w b with
    | some a', some b' => some (.eq a' b')
    | _, _ => none
  | .and a b => match predUnshiftCols w a, predUnshiftCols w b with
    | some a', some b' => some (.and a' b')
    | _, _ => none
  | .or a b => match predUnshiftCols w a, predUnshiftCols w b with
    | some a', some b' => some (.or a' b')
    | _, _ => none
  | .neg p => match predUnshiftCols w p with
    | some p' => some (.neg p')
    | none => none

theorem exprUnshiftCols_eval (a b : Row) :
    ∀ {e e' : Expr}, exprUnshiftCols a.length e = some e' →
      e.eval (a ++ b) = e'.eval b
  | .lit _, _, h => by cases h; rfl
  | .col i, _, h => by
    unfold exprUnshiftCols at h
    split at h
    · next hle =>
      cases h
      simp [Expr.eval, Row.atCol, List.getElem?_append_right hle]
    · cases h
  | .abs x, _, h => by
    unfold exprUnshiftCols at h
    cases hx : exprUnshiftCols a.length x with
    | none => simp [hx] at h
    | some x' =>
      simp only [hx, Option.some.injEq] at h
      subst h
      simp [Expr.eval, exprUnshiftCols_eval a b hx]
  | .add x y, _, h => by
    unfold exprUnshiftCols at h
    cases hx : exprUnshiftCols a.length x with
    | none => simp [hx] at h
    | some x' =>
      cases hy : exprUnshiftCols a.length y with
      | none => simp [hx, hy] at h
      | some y' =>
        simp only [hx, hy, Option.some.injEq] at h
        subst h
        simp [Expr.eval, exprUnshiftCols_eval a b hx, exprUnshiftCols_eval a b hy]
  | .call builtin x y, _, h => by
    unfold exprUnshiftCols at h
    cases hx : exprUnshiftCols a.length x with
    | none => simp [hx] at h
    | some x' =>
      cases hy : exprUnshiftCols a.length y with
      | none => simp [hx, hy] at h
      | some y' =>
        simp only [hx, hy, Option.some.injEq] at h
        subst h
        simp [Expr.eval, exprUnshiftCols_eval a b hx, exprUnshiftCols_eval a b hy]
  | .mul x y, _, h => by
    unfold exprUnshiftCols at h
    cases hx : exprUnshiftCols a.length x with
    | none => simp [hx] at h
    | some x' =>
      cases hy : exprUnshiftCols a.length y with
      | none => simp [hx, hy] at h
      | some y' =>
        simp only [hx, hy, Option.some.injEq] at h
        subst h
        simp [Expr.eval, exprUnshiftCols_eval a b hx, exprUnshiftCols_eval a b hy]

theorem predUnshiftCols_eval (a b : Row) :
    ∀ {p p' : Pred}, predUnshiftCols a.length p = some p' →
      p.eval (a ++ b) = p'.eval b
  | .const _, _, h => by cases h; rfl
  | .unknown, _, h => by cases h; rfl
  | .isNull x, _, h => by
    unfold predUnshiftCols at h
    cases hx : exprUnshiftCols a.length x with
    | none => simp [hx] at h
    | some x' =>
      simp only [hx, Option.some.injEq] at h
      subst h
      simp [Pred.eval, exprUnshiftCols_eval a b hx]
  | .notDistinct x y, _, h => by
    unfold predUnshiftCols at h
    cases hx : exprUnshiftCols a.length x with
    | none => simp [hx] at h
    | some x' =>
      cases hy : exprUnshiftCols a.length y with
      | none => simp [hx, hy] at h
      | some y' =>
        simp only [hx, hy, Option.some.injEq] at h
        subst h
        simp [Pred.eval, exprUnshiftCols_eval a b hx, exprUnshiftCols_eval a b hy]
  | .gt x y, _, h => by
    unfold predUnshiftCols at h
    cases hx : exprUnshiftCols a.length x with
    | none => simp [hx] at h
    | some x' =>
      cases hy : exprUnshiftCols a.length y with
      | none => simp [hx, hy] at h
      | some y' =>
        simp only [hx, hy, Option.some.injEq] at h
        subst h
        simp [Pred.eval, exprUnshiftCols_eval a b hx, exprUnshiftCols_eval a b hy]
  | .eq x y, _, h => by
    unfold predUnshiftCols at h
    cases hx : exprUnshiftCols a.length x with
    | none => simp [hx] at h
    | some x' =>
      cases hy : exprUnshiftCols a.length y with
      | none => simp [hx, hy] at h
      | some y' =>
        simp only [hx, hy, Option.some.injEq] at h
        subst h
        simp [Pred.eval, exprUnshiftCols_eval a b hx, exprUnshiftCols_eval a b hy]
  | .and x y, _, h => by
    unfold predUnshiftCols at h
    cases hx : predUnshiftCols a.length x with
    | none => simp [hx] at h
    | some x' =>
      cases hy : predUnshiftCols a.length y with
      | none => simp [hx, hy] at h
      | some y' =>
        simp only [hx, hy, Option.some.injEq] at h
        subst h
        simp [Pred.eval, predUnshiftCols_eval a b hx, predUnshiftCols_eval a b hy]
  | .or x y, _, h => by
    unfold predUnshiftCols at h
    cases hx : predUnshiftCols a.length x with
    | none => simp [hx] at h
    | some x' =>
      cases hy : predUnshiftCols a.length y with
      | none => simp [hx, hy] at h
      | some y' =>
        simp only [hx, hy, Option.some.injEq] at h
        subst h
        simp [Pred.eval, predUnshiftCols_eval a b hx, predUnshiftCols_eval a b hy]
  | .neg x, _, h => by
    unfold predUnshiftCols at h
    cases hx : predUnshiftCols a.length x with
    | none => simp [hx] at h
    | some x' =>
      simp only [hx, Option.some.injEq] at h
      subst h
      simp [Pred.eval, predUnshiftCols_eval a b hx]

theorem predUnshiftCols_test (a b : Row) {p p' : Pred}
    (h : predUnshiftCols a.length p = some p') :
    test p (a ++ b) = test p' b :=
  congrArg Truth.accept (predUnshiftCols_eval a b h)

end SummonDB
