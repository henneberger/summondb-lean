/- Port of ~/orchiddb/cypher-lean @ 42a2cfa, CypherLean/Factorization/Hypergraph.lean. -/
import SummonDB.Portfolio.Algebra.Equivalence

namespace SummonDB.Portfolio.Algebra
variable {V K : Type}

/-- A hyperedge connects its first vertex to every other vertex. -/
def links (edges : List (List V)) : List (V × V) :=
  edges.flatMap fun
    | [] => []
    | v :: vs => vs.map (v,·)

def component [BEq V] (edges : List (List V)) (v : V) :=
  Analysis.Equivalence.classOf (links edges) v

theorem component_iff [BEq V] [LawfulBEq V] (edges : List (List V)) (v u : V) :
    u ∈ component edges v ↔ ∀ P : V → Prop, P v →
      (∀ e ∈ links edges, P e.1 ↔ P e.2) → P u :=
  Analysis.Equivalence.classOf_iff _ _ _

/-- Preserve vertex order and include isolated vertices. -/
def components [BEq V] (vertices : List V) (edges : List (List V)) :=
  vertices.foldl (fun (acc : List (List V)) v =>
    if acc.any (·.contains v) then acc else
      let reached := component edges v
      acc ++ [vertices.filter reached.contains]) []

def lookupKeys [BEq K] (n : Nat) (edges : List ((Nat × K) × (Nat × K))) :
    Option (List K) := do
  guard (n > 0 && edges.all fun ((i,_),(j,_)) => i < n && j < n && i != j)
  let vertices := List.range n
  let reached := component (edges.map fun e => [e.1.1,e.2.1]) 0
  guard (vertices.all reached.contains)
  let labels := edges.flatMap fun (a,b) => [a,b]
  vertices.mapM fun pos => do
    let [k] := (labels.filterMap fun (i,k) => if i == pos then some k else none).eraseDups | none
    return k

end SummonDB.Portfolio.Algebra
