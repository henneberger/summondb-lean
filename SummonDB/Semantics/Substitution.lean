import SummonDB.Semantics.Values

namespace SummonDB

def Pred.mapExpr (f : Expr → Expr) : Pred → Pred
  | .unknown => .unknown
  | .isNull a => .isNull (f a)
  | .notDistinct a b => .notDistinct (f a) (f b)
  | .gt a b => .gt (f a) (f b)
  | .eq a b => .eq (f a) (f b)
  | .and a b => .and (a.mapExpr f) (b.mapExpr f)
  | .or a b => .or (a.mapExpr f) (b.mapExpr f)
  | .neg a => .neg (a.mapExpr f)
  | .const v => .const v

theorem Pred.map_eval (f : Expr → Expr) (r s : Row)
    (h : ∀ e, (f e).eval r = e.eval s) (p : Pred) :
    (p.mapExpr f).eval r = p.eval s := by
  induction p <;> simp_all [mapExpr, eval]

def Expr.substCols (es : List Expr) : Expr → Expr
  | .abs a => .abs (a.substCols es)
  | .col i => es[i]?.getD (.lit .null)
  | .add a b => .add (a.substCols es) (b.substCols es)
  | .call builtin a b => .call builtin (a.substCols es) (b.substCols es)
  | .mul a b => .mul (a.substCols es) (b.substCols es)
  | .lit v => .lit v

theorem Expr.subst_eval (es : List Expr) (r : Row) (e : Expr) :
    (e.substCols es).eval r = e.eval (project es r) := by
  induction e with
  | col i =>
    simp only [substCols, eval, Row.atCol, project, List.getElem?_map]
    cases es[i]? <;> rfl
  | _ => simp_all [substCols, eval]

end SummonDB
