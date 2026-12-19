import Mathlib.Data.List.Dedup

namespace SummonDB.DP

variable {α : Type}

/-- Cache the score of the incumbent instead of repeatedly costing it. -/
def pick (c : α → Nat) : List α → α → Nat × α
  | [], x => (c x, x)
  | y :: ys, x =>
    let a := pick c ys x
    let v := c y
    if v < a.1 then (v, y) else a

theorem pick_spec (c : α → Nat) (xs : List α) (x : α) :
    (pick c xs x).2 ∈ x :: xs ∧ (pick c xs x).1 = c (pick c xs x).2 ∧
    ∀ y ∈ x :: xs, c (pick c xs x).2 ≤ c y := by
  induction xs with
  | nil => simp [pick]
  | cons z zs ih =>
    obtain ⟨hm, he, hl⟩ := ih
    rw [pick]
    split
    · refine ⟨by simp, rfl, ?_⟩
      intro y hy
      change c z ≤ c y
      rcases List.mem_cons.mp hy with rfl | hy
      · have := hl y (by simp)
        omega
      rcases List.mem_cons.mp hy with rfl | hy
      · exact le_rfl
      have := hl y (by simp [hy])
      omega
    · refine ⟨by simp only [List.mem_cons] at *; tauto, he, ?_⟩
      intro y hy
      by_cases h : y = z
      · subst y; omega
      apply hl
      simp only [List.mem_cons] at *
      tauto

end SummonDB.DP
