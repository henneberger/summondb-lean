import SummonDB.Rewrite.Pattern
import SummonDB.Semantics.Predicates

namespace SummonDB.DAG

def filterIntoJoin : FilterRule where
  match? p
    | .join .inner q i j => some [.join .inner (.and p q) i j]
    | _ => none
  sound := by
    intro p n out h db g
    cases n <;> try simp at h
    case join k q i j =>
      cases k <;> simp at h
      subst out
      change joinRows .inner (.and p q) (read (tables db g) i) (read (tables db g) j) = _
      simp only [Node.exec, joinRows, List.filter_filter, show test (.and p q) =
        (fun r => test p r && test q r) from funext (test_and p q)]

end SummonDB.DAG
