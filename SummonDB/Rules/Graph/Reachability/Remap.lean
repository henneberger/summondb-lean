import SummonDB.Metadata.Properties
import SummonDB.Rewrite.Expansion
import SummonDB.Rules.Expression.Simplify
import SummonDB.Semantics.Predicates
import SummonDB.Semantics.Substitution

namespace SummonDB.Rules.Graph.Reachability
open SummonDB.DAG

/-! ## Column Bounds and Shifting for Cross-Relation Edge Predicates -/

def exprColsBelow (w : Nat) : Expr → Bool
  | .abs x => exprColsBelow w x
  | .lit _ => true
  | .col i => decide (i < w)
  | .add a b | .mul a b => exprColsBelow w a && exprColsBelow w b

def predColsBelow (w : Nat) : Pred → Bool
  | .const _ | .unknown => true
  | .isNull a => exprColsBelow w a
  | .notDistinct a b | .gt a b | .eq a b => exprColsBelow w a && exprColsBelow w b
  | .and a b | .or a b => predColsBelow w a && predColsBelow w b
  | .neg p => predColsBelow w p

def predKeepColsBelow (w : Nat) : Pred → Pred
  | .and a b => .and (predKeepColsBelow w a) (predKeepColsBelow w b)
  | p => if predColsBelow w p then p else .const true

def exprShiftCols (w : Nat) : Expr → Expr
  | .abs x => .abs (exprShiftCols w x)
  | .lit v => .lit v
  | .col i => .col (w + i)
  | .add a b => .add (exprShiftCols w a) (exprShiftCols w b)
  | .mul a b => .mul (exprShiftCols w a) (exprShiftCols w b)

def predShiftCols (w : Nat) (p : Pred) : Pred :=
  p.mapExpr (exprShiftCols w)

theorem expr_eval_append_left (a b : Row) :
    ∀ e : Expr, exprColsBelow a.length e = true → e.eval (a ++ b) = e.eval a
  | .abs x, h => by simp [Expr.eval, expr_eval_append_left a b x h]
  | .lit _, _ => rfl
  | .col i, h => by
    have hi : i < a.length := of_decide_eq_true h
    simp [Expr.eval, Row.atCol, List.getElem?_append_left hi]
  | .add x y, h => by
    simp only [exprColsBelow, Bool.and_eq_true] at h
    simp [Expr.eval, expr_eval_append_left a b x h.1, expr_eval_append_left a b y h.2]
  | .mul x y, h => by
    simp only [exprColsBelow, Bool.and_eq_true] at h
    simp [Expr.eval, expr_eval_append_left a b x h.1, expr_eval_append_left a b y h.2]

theorem pred_eval_append_left (a b : Row) :
    ∀ p : Pred, predColsBelow a.length p = true → p.eval (a ++ b) = p.eval a
  | .const _, _ => rfl
  | .unknown, _ => rfl
  | .isNull x, h => by simp [Pred.eval, expr_eval_append_left a b x h]
  | .notDistinct x y, h => by
    simp only [predColsBelow, Bool.and_eq_true] at h
    simp [Pred.eval, expr_eval_append_left a b x h.1, expr_eval_append_left a b y h.2]
  | .gt x y, h => by
    simp only [predColsBelow, Bool.and_eq_true] at h
    simp [Pred.eval, expr_eval_append_left a b x h.1, expr_eval_append_left a b y h.2]
  | .eq x y, h => by
    simp only [predColsBelow, Bool.and_eq_true] at h
    simp [Pred.eval, expr_eval_append_left a b x h.1, expr_eval_append_left a b y h.2]
  | .and p q, h => by
    simp only [predColsBelow, Bool.and_eq_true] at h
    simp [Pred.eval, pred_eval_append_left a b p h.1, pred_eval_append_left a b q h.2]
  | .or p q, h => by
    simp only [predColsBelow, Bool.and_eq_true] at h
    simp [Pred.eval, pred_eval_append_left a b p h.1, pred_eval_append_left a b q h.2]
  | .neg p, h => by simp [Pred.eval, pred_eval_append_left a b p h]

theorem pred_test_keepColsBelow_append (a b : Row) :
    ∀ p : Pred, test p a = true → test (predKeepColsBelow a.length p) (a ++ b) = true
  | .and p q, h => by
    simp only [test_and, Bool.and_eq_true] at h
    simp only [predKeepColsBelow, test_and, Bool.and_eq_true]
    exact ⟨pred_test_keepColsBelow_append a b p h.1, pred_test_keepColsBelow_append a b q h.2⟩
  | .const v, h => by simp [predKeepColsBelow, predColsBelow]; exact h
  | .unknown, h => by simp [test, Pred.eval, Truth.accept] at h
  | .isNull x, h => by
    unfold predKeepColsBelow
    split
    · next hc => simp only [test, pred_eval_append_left a b _ hc]; exact h
    · rfl
  | .notDistinct x y, h => by
    unfold predKeepColsBelow
    split
    · next hc => simp only [test, pred_eval_append_left a b _ hc]; exact h
    · rfl
  | .gt x y, h => by
    unfold predKeepColsBelow
    split
    · next hc => simp only [test, pred_eval_append_left a b _ hc]; exact h
    · rfl
  | .eq x y, h => by
    unfold predKeepColsBelow
    split
    · next hc => simp only [test, pred_eval_append_left a b _ hc]; exact h
    · rfl
  | .or p q, h => by
    unfold predKeepColsBelow
    split
    · next hc => simp only [test, pred_eval_append_left a b _ hc]; exact h
    · rfl
  | .neg p, h => by
    unfold predKeepColsBelow
    split
    · next hc => simp only [test, pred_eval_append_left a b _ hc]; exact h
    · rfl

theorem expr_eval_shiftCols_append (a b : Row) :
    ∀ e : Expr, (exprShiftCols a.length e).eval (a ++ b) = e.eval b
  | .abs x => by simp [exprShiftCols, Expr.eval, expr_eval_shiftCols_append a b x]
  | .lit _ => rfl
  | .col i => by
    simp [exprShiftCols, Expr.eval, Row.atCol,
      List.getElem?_append_right (Nat.le_add_right a.length i)]
  | .add x y => by
    simp [exprShiftCols, Expr.eval,
      expr_eval_shiftCols_append a b x, expr_eval_shiftCols_append a b y]
  | .mul x y => by
    simp [exprShiftCols, Expr.eval,
      expr_eval_shiftCols_append a b x, expr_eval_shiftCols_append a b y]

theorem pred_eval_shiftCols_append (a b : Row) (p : Pred) :
    (predShiftCols a.length p).eval (a ++ b) = p.eval b :=
  Pred.map_eval (exprShiftCols a.length) (a ++ b) b (expr_eval_shiftCols_append a b) p

theorem pred_test_shiftCols_append (a b : Row) (p : Pred) :
    test (predShiftCols a.length p) (a ++ b) = test p b :=
  congrArg Truth.accept (pred_eval_shiftCols_append a b p)

end SummonDB.Rules.Graph.Reachability
