import SummonDB.Rewrite.Pattern

namespace SummonDB.DAG

def reorderFilters : FilterRule where
  match? p
    | .filter q i => some [.filter q 0, .filter p i]
    | _ => none
  sound := by
    intro p n out h db g
    cases n <;> simp at h
    subst out
    simp only [eval, List.cons_append, List.nil_append, tables_cons, read, List.getElem?_cons_zero,
      Option.getD_some, Node.exec, List.filter_filter, Bool.and_comm]

def swapFilters := reorderFilters.expand.toPass "swapFilters"

end SummonDB.DAG
