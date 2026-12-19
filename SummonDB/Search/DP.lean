import SummonDB.Search.Exploration
import SummonDB.Search.Selection
import SummonDB.Search.Budget

namespace SummonDB.DP

variable {α : Type}

variable [DecidableEq α] [Hashable α]

def solve (c : α → Nat) (fs : List (α → α)) (x : α) (width : Option Nat := none) :=
  (pick c (states (width.elim id (beam c)) fs [x]) x).2

theorem solve_mem (c : α → Nat) (fs : List (α → α)) (x : α) (w : Option Nat) :
    Path fs x (solve c fs x w) := by
  have self (rs : List (α → α)) : Path rs x x := by
    induction rs with
    | nil => rfl
    | cons _ _ ih => exact .inl ih
  have ht : ∀ xs y, y ∈ w.elim id (beam c) xs → y ∈ xs := by
    cases w with
    | none => exact fun _ _ h => h
    | some n => exact beam_subset c n
  have h : solve c fs x w ∈ x :: states (w.elim id (beam c)) fs [x] := (pick_spec _ _ _).1
  rcases List.mem_cons.mp h with h | h
  · rw [h]; exact self fs
  · simpa using (complete _ _ _).mp (subset _ ht fs _ _ h)

theorem solve_le (c : α → Nat) (fs : List (α → α)) (x : α) (w : Option Nat) :
    c (solve c fs x w) ≤ c x :=
  (pick_spec c (states (w.elim id (beam c)) fs [x]) x).2.2 x (by simp)

theorem optimal (c : α → Nat) (fs : List (α → α)) (x y : α) (h : Path fs x y) :
    c (solve c fs x) ≤ c y :=
  (pick_spec c (states id fs [x]) x).2.2 y
    (List.mem_cons_of_mem _ ((complete _ _ _).mpr ⟨x, by simp, h⟩))

end SummonDB.DP
