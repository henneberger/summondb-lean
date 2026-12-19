import SummonDB.Semantics.Laws.Projection

namespace SummonDB

/-- Exact expression lineage through a projection or a composition of projections. -/
structure Lineage (projectRow : Row → Row) where
  substitute : Expr → Expr
  correct : ∀ r e, (substitute e).eval r = e.eval (projectRow r)

namespace Lineage

def projection (es : List Expr) : Lineage (project es) :=
  ⟨Expr.substCols es, Expr.subst_eval es⟩

variable {f g : Row → Row}

def compose (a : Lineage f) (b : Lineage g) : Lineage (g ∘ f) :=
  ⟨a.substitute ∘ b.substitute, fun r e => (a.correct r _).trans (b.correct (f r) e)⟩

def predicate (a : Lineage f) (p : Pred) := p.mapExpr a.substitute

theorem test_predicate (a : Lineage f) (p : Pred) :
    test (a.predicate p) = test p ∘ f := p.test_mapExpr _ _ a.correct

end Lineage
end SummonDB
