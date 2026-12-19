import SummonDB.Semantics.Substitution

namespace SummonDB

theorem Pred.test_mapExpr (p : Pred) (f : Expr → Expr) (transform : Row → Row)
    (h : ∀ r e, (f e).eval r = e.eval (transform r)) :
    test (p.mapExpr f) = test p ∘ transform :=
  funext fun r => congrArg Truth.accept (Pred.map_eval _ _ _ (h r) p)

end SummonDB
