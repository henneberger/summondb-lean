import SummonDB.Search.Memo

namespace SummonDB.DP

variable {α : Type}

/-- Subsequence semantics, independent of the memo table. -/
def Path : List (α → α) → α → α → Prop
  | [], x, y => y = x
  | f :: fs, x, y => Path fs x y ∨ Path fs (f x) y

theorem Path.refl (fs : List (α → α)) (x : α) : Path fs x x := by
  induction fs with
  | nil => rfl
  | cons _ _ ih => exact .inl ih

variable [DecidableEq α] [Hashable α]

/-- The key is (pass position, entire plan). Equal keys have identical futures. -/
def states (trim : List α → List α) : List (α → α) → List α → List α
  | [], xs => xs
  | f :: fs, xs => states trim fs (trim (unique (xs ++ xs.map f)))

theorem complete (fs : List (α → α)) (xs : List α) (y : α) :
    y ∈ states id fs xs ↔ ∃ x ∈ xs, Path fs x y := by
  induction fs generalizing xs with
  | nil => simp [states, Path]
  | cons f fs ih =>
    rw [states, ih]
    simp only [id, mem_unique, List.mem_append, List.mem_map, Path]
    constructor
    · rintro ⟨z, hz | ⟨x, hx, rfl⟩, h⟩
      · exact ⟨z, hz, .inl h⟩
      · exact ⟨x, hx, .inr h⟩
    · rintro ⟨x, hx, h | h⟩
      · exact ⟨x, .inl hx, h⟩
      · exact ⟨f x, .inr ⟨x, hx, rfl⟩, h⟩

theorem subset (trim : List α → List α) (ht : ∀ xs y, y ∈ trim xs → y ∈ xs)
    (fs : List (α → α)) (xs : List α) (y : α) (hy : y ∈ states trim fs xs) :
    y ∈ states id fs xs := by
  induction fs generalizing xs with
  | nil => exact hy
  | cons f fs ih =>
    rw [states] at hy ⊢
    obtain ⟨z, hz, h⟩ := (complete _ _ _).mp (ih _ hy)
    exact (complete _ _ _).mpr ⟨z, ht _ _ hz, h⟩

end SummonDB.DP
