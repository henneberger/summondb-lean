import SummonDB.Search.Budget.Beam

namespace SummonDB.DP

variable {α : Type}

theorem beam_subset (c : α → Nat) (w : Nat) (xs : List α) (y : α)
    (h : y ∈ beam c w xs) : y ∈ xs := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_mergeSort.mp (List.mem_of_mem_take ha))
  exact hx

end SummonDB.DP
