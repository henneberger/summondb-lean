import SummonDB.Rewrite.Pattern
import SummonDB.Metadata.Lineage.Projection

namespace SummonDB.DAG

def filterThroughProject : FilterRule where
  match? p
    | .project es j => some [.calc ((Lineage.projection es).predicate p) es j]
    | _ => none
  sound := by
    intro p n out h db g
    cases n <;> try simp at h
    case project es j =>
      subst out
      have hp : test ((Lineage.projection es).predicate p) = test p ∘ project es :=
        (Lineage.projection es).test_predicate p
      change ((read (tables db g) j).filter (test ((Lineage.projection es).predicate p))).map (project es) = _
      simp only [Node.exec, List.filter_map, hp]

end SummonDB.DAG
