/- Port of ~/orchiddb/cypher-lean @ 42a2cfa, CypherLean/Factorization/Decomposition.lean. -/
import SummonDB.Portfolio.Algebra.Candidates
import SummonDB.Portfolio.Algebra.Hypergraph

namespace SummonDB.Portfolio.Algebra
variable {V : Type} [BEq V]

/-- Bind the separator first. An edge with several remaining vertices
still connects them, even when its first vertex was removed. -/
def residualComponents (vertices : List V) (edges : List (List V)) (bound : List V) :=
  let keep := fun v => !bound.contains v
  components (vertices.filter keep) (edges.map (·.filter keep))

/-- Enumerate only on request. Callers can supply a small separator budget. -/
def separators (width : Nat) (vertices : List V) (edges : List (List V)) :=
  (subsets width vertices).filter fun keys =>
    decide (1 < (residualComponents vertices edges keys).length)

theorem separators_iff (width : Nat) (vertices : List V) (edges : List (List V)) (keys : List V) :
    keys ∈ separators width vertices edges ↔ keys.Sublist vertices ∧ keys.length ≤ width ∧
      1 < (residualComponents vertices edges keys).length := by
  simp [separators,subsets_iff,and_assoc]

end SummonDB.Portfolio.Algebra
