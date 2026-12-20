import SummonDB.Rules.Expression.Builtin
import Mathlib.Algebra.Order.Field.Rat
import SummonDB.Semantics.Values

namespace SummonDB

def Expr.reduce : Expr → Expr
  | .abs (.lit x) => .lit x.absolute
  | .abs (.abs e) => .abs e
  | .add (.lit x) (.lit y) => .lit (Cell.arith (· + ·) x y)
  | .mul (.lit x) (.lit y) => .lit (Cell.arith (· * ·) x y)
  | .call op (.lit x) (.lit y) => .lit (op.eval x y)
  | .call op a b => optimizeCall op a b
  | e => e

theorem Cell.absolute_idem (x : Cell) : x.absolute.absolute = x.absolute := by
  unfold absolute
  cases x.number? with
  | none => rfl
  | some q =>
    simp only [num, number?]
    split
    · next h =>
        simp [not_lt.mpr (neg_nonneg.mpr h.le)]
    · next h => simp [h]

theorem Expr.reduce_eval (r : Row) (e : Expr) : e.reduce.eval r = e.eval r := by
  unfold reduce
  split <;> simp [eval, Cell.absolute_idem, optimizeCall_eval]

end SummonDB
