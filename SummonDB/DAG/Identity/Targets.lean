import SummonDB.DAG.MultiRoot

namespace SummonDB.DAG

def matchingIds (g : Graph) (accepts : Node → Bool) : List NodeId :=
  g.reverse.zipIdx.filterMap fun (n, i) => if accepts n then some i else none

theorem matchingIds_lt {g : Graph} {accepts : Node → Bool} {i : NodeId}
    (h : i ∈ matchingIds g accepts) : i < g.length := by
  obtain ⟨⟨n,j⟩, hj, hi⟩ := List.mem_filterMap.mp h
  simp only at hi
  split at hi
  · cases hi
    have := List.snd_lt_of_mem_zipIdx hj
    simpa using this
  · contradiction

end SummonDB.DAG
