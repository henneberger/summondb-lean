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

/-- Push a filter through a `.calc` node by pulling the filter predicate back through the
calc's projection lineage and conjoining it with the calc's existing predicate. -/
def filterThroughCalc : FilterRule where
  match? p
    | .calc q es j => some [.calc (.and q ((Lineage.projection es).predicate p)) es j]
    | _ => none
  sound := by
    intro p n out h db g
    cases n <;> try simp at h
    case «calc» q es j =>
      subst out
      have hp : test ((Lineage.projection es).predicate p) = test p ∘ project es :=
        (Lineage.projection es).test_predicate p
      change ((read (tables db g) j).filter
          (test (.and q ((Lineage.projection es).predicate p)))).map (project es) =
        (((read (tables db g) j).filter (test q)).map (project es)).filter (test p)
      rw [List.filter_map, ← hp, List.filter_filter]
      congr 1
      apply List.filter_congr
      intro r _
      simp [test_and, Bool.and_comm]

end SummonDB.DAG
