import SummonDB.IR.Predicates.Core
import SummonDB.Semantics.Builtin

namespace SummonDB

def Expr.eval (r : Row) : Expr → Cell
  | .call op a b => op.eval (a.eval r) (b.eval r)
  | .abs x => (x.eval r).absolute
  | .lit v => v
  | .col i => Row.atCol r i
  | .add a b => Cell.arith (· + ·) (a.eval r) (b.eval r)
  | .mul a b => Cell.arith (· * ·) (a.eval r) (b.eval r)

def Pred.eval (r : Row) : Pred → Truth
  | .const b => some b
  | .unknown => none
  | .isNull a => some (decide (a.eval r = .null))
  | .notDistinct a b => some (decide (a.eval r = b.eval r))
  | .gt a b => (a.eval r).sqlGt (b.eval r)
  | .eq a b => (a.eval r).sqlEq (b.eval r)
  | .and a b => Truth.and (a.eval r) (b.eval r)
  | .or a b => Truth.or (a.eval r) (b.eval r)
  | .neg p => Truth.neg (p.eval r)

def project (es : List Expr) (r : Row) := es.map (Expr.eval r)
def test (p : Pred) (r : Row) := Truth.accept (p.eval r)

end SummonDB
