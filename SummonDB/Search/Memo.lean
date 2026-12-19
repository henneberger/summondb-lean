import Mathlib.Data.List.Dedup
import Std.Data.HashSet.Lemmas

namespace SummonDB.DP

variable {α : Type}

variable [DecidableEq α] [Hashable α]

/-- Keep the first occurrence. Equality checks resolve hash collisions. -/
private def collect (seen : Std.HashSet α) (acc : List α) : List α → List α
  | [] => acc.reverse
  | x :: xs =>
    if x ∈ seen then collect seen acc xs
    else collect (seen.insert x) (x :: acc) xs

private theorem collect_mem (seen : Std.HashSet α) (acc xs : List α) (a : α) :
    a ∈ collect seen acc xs ↔ a ∈ acc ∨ (a ∉ seen ∧ a ∈ xs) := by
  induction xs generalizing seen acc with
  | nil => simp [collect]
  | cons x xs ih =>
    rw [collect]
    split <;> rw [ih] <;> simp only [List.mem_cons, Std.HashSet.mem_insert, beq_iff_eq]
    all_goals by_cases h : a = x
    all_goals first | (subst a; simp_all) | (simp_all [Ne.symm h])

def unique (xs : List α) := collect ∅ [] xs

theorem mem_unique (xs : List α) (a : α) : a ∈ unique xs ↔ a ∈ xs := by
  simp [unique, collect_mem]

private theorem collect_nodup (seen : Std.HashSet α) (acc xs : List α)
    (ha : acc.Nodup) (hs : ∀ a ∈ acc, a ∈ seen) : (collect seen acc xs).Nodup := by
  induction xs generalizing seen acc with
  | nil => exact List.nodup_reverse.mpr ha
  | cons x xs ih =>
    rw [collect]
    split
    · exact ih _ _ ha hs
    · next h =>
      apply ih
      · exact List.nodup_cons.mpr ⟨fun hx => h (hs x hx), ha⟩
      · intro a hm
        rcases List.mem_cons.mp hm with rfl | hm
        · simp
        · exact Std.HashSet.mem_insert.mpr (.inr (hs a hm))

theorem unique_nodup (xs : List α) : (unique xs).Nodup :=
  collect_nodup ∅ [] xs (by simp) (by simp)

end SummonDB.DP
