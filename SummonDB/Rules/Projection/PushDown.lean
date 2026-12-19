import SummonDB.Rewrite.Pattern
import SummonDB.Semantics.Substitution

namespace SummonDB.DAG

def filterThroughProject : FilterRule where
  match? p
    | .project es j => some [.calc (p.mapExpr (Expr.substCols es)) es j]
    | _ => none
  sound := by
    intro p n out h db g
    cases n <;> try simp at h
    case project es j =>
      subst out
      have hp : test (p.mapExpr (Expr.substCols es)) = test p ∘ project es :=
        funext fun r => congrArg Truth.accept (Pred.map_eval _ _ _ (Expr.subst_eval es r) p)
      change ((read (tables db g) j).filter (test (p.mapExpr (Expr.substCols es)))).map (project es) = _
      simp only [Node.exec, List.filter_map, hp]

end SummonDB.DAG
