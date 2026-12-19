import Mathlib.Data.List.Dedup

namespace SummonDB.DP

variable {α : Type}

def rankedByCost (c : α → Nat) (xs : List α) :=
  (xs.map fun x => (c x, x)).mergeSort (fun a b => a.1 ≤ b.1)

def beam (c : α → Nat) (width : Nat) (xs : List α) :=
  ((rankedByCost c xs).take width).map Prod.snd

theorem beam_subset (c : α → Nat) (w : Nat) (xs : List α) (y : α)
    (h : y ∈ beam c w xs) : y ∈ xs := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_mergeSort.mp (List.mem_of_mem_take ha))
  exact hx

end SummonDB.DP
