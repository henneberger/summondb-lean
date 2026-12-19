import SummonDB.Rules.Expression.Folding
import SummonDB.Rules.Predicate.Folding
import SummonDB.Rewrite.Scalar
import SummonDB.Rewrite.Composition

namespace SummonDB

def reduction : DAG.Scalar where
  expr := Expr.reduce
  pred := Pred.reduce
  expr_sound := Expr.reduce_eval
  pred_sound := Pred.reduce_eval

def Expr.simplify := reduction.walk
def Pred.simplify := reduction.visit

@[simp] theorem Expr.sound (r : Row) (e : Expr) : e.simplify.eval r = e.eval r :=
  reduction.walk_sound r e

@[simp] theorem Pred.sound (r : Row) (p : Pred) : p.simplify.eval r = p.eval r :=
  reduction.visit_sound r p

def DAG.simplify := reduction.localRule.toPass "simplify"

end SummonDB
