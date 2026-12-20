import SummonDB.Search.Selection.Incumbent

namespace SummonDB.DP

variable {α : Type}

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

theorem pick_tie_keeps_input (c : α → Nat) (xs : List α) (x : α)
    (h : ∀ y ∈ xs, c x ≤ c y) : (pick c xs x).2 = x := by
  induction xs with
  | nil => rfl
  | cons z zs ih =>
    have hzs : (pick c zs x).2 = x := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hcost : (pick c zs x).1 = c x := by
      have hspec := (pick_spec c zs x).2.1
      rwa [hzs] at hspec
    have hz : c x ≤ c z := h z List.mem_cons_self
    rw [pick]
    simp only [hcost, show ¬ c z < c x by omega, ↓reduceIte, hzs]

theorem pick_eq_of_score_eq {c₁ c₂ : α → Nat} (h : ∀ a, c₁ a = c₂ a) (xs : List α) (x : α) :
    pick c₁ xs x = pick c₂ xs x := by
  induction xs with
  | nil => simp [pick, h]
  | cons z zs ih => simp [pick, ih, h]

end SummonDB.DP
