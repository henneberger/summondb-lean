import SummonDB.Rewrite.Pattern

namespace SummonDB.DAG

def filterThroughUnion : FilterRule where
  match? p
    | .union true i j => some [.union true 0 1, .filter p (i+1), .filter p j]
    | _ => none
  sound := by
    intro p n out h db g
    cases n <;> try simp at h
    case union all i j =>
      cases all <;> simp at h
      subst out
      change ((read (tables db g) i).filter (test p) ++ (read (tables db g) j).filter (test p)) =
        ((read (tables db g) i) ++ (read (tables db g) j)).filter (test p)
      rw [List.filter_append]

end SummonDB.DAG
