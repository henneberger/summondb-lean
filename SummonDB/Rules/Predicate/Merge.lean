import SummonDB.Rewrite.Pattern
import SummonDB.Semantics.Predicates

namespace SummonDB.DAG

def mergeFilters : FilterRule where
  match? p
    | .filter q i => some [.filter (.and p q) i]
    | _ => none
  sound := by
    intro p n out h db g
    cases n <;> simp at h
    subst out
    simp only [eval, List.cons_append, List.nil_append, tables_cons, read, List.getElem?_cons_zero,
      Option.getD_some, Node.exec, List.filter_filter]
    congr 1
    funext r
    simp

end SummonDB.DAG
