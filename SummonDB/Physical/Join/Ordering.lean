import SummonDB.Physical.Join.EquiIndex

namespace SummonDB.Physical

/-!
## Observable Order Preservation
-/

theorem sortKey_compareRows_append_left (key : SortKey) (a₁ a₂ b₁ b₂ : Row)
    (h1 : key.col < a₁.length) (h2 : key.col < a₂.length) :
    key.compareRows (a₁ ++ b₁) (a₂ ++ b₂) = key.compareRows a₁ a₂ := by
  simp only [SortKey.compareRows, atCol_append_left a₁ b₁ h1, atCol_append_left a₂ b₂ h2]

theorem compareRows_append_left (keys : List SortKey) (a₁ a₂ b₁ b₂ : Row)
    (h1 : ∀ k ∈ keys, k.col < a₁.length) (h2 : ∀ k ∈ keys, k.col < a₂.length) :
    compareRows (a₁ ++ b₁) (a₂ ++ b₂) keys = compareRows a₁ a₂ keys := by
  induction keys with
  | nil => rfl
  | cons k ks ih =>
    simp only [compareRows]
    rw [sortKey_compareRows_append_left k a₁ a₂ b₁ b₂
      (h1 k List.mem_cons_self) (h2 k List.mem_cons_self)]
    cases k.compareRows a₁ a₂ <;> simp [ih
      (fun k' hk' => h1 k' (List.mem_cons_of_mem k hk'))
      (fun k' hk' => h2 k' (List.mem_cons_of_mem k hk'))]

private theorem sortKey_compareRows_refl (key : SortKey) (r : Row) :
    key.compareRows r r = .eq := by
  simp [SortKey.compareRows]

theorem compareRows_refl (keys : List SortKey) (r : Row) :
    compareRows r r keys = .eq := by
  induction keys with
  | nil => rfl
  | cons k ks ih => simp [compareRows, sortKey_compareRows_refl, ih]

/-- Observable outer order (ascending or descending, any `nullsFirst`) is preserved by
    `indexedEquiInnerJoin` on left-side sort keys. -/
theorem indexedEquiInnerJoin_preserves_outer_order (spec : EquiJoinSpec)
    (keys : List SortKey) (left right : Table)
    (hWidth : ∀ a ∈ left, a.length = spec.leftWidth)
    (hBounds : ∀ k ∈ spec.keys, k.leftCol < spec.leftWidth)
    (hKeys : ∀ k ∈ keys, k.col < spec.leftWidth)
    (hSorted : left.Pairwise fun a₁ a₂ => compareRows a₁ a₂ keys != .gt) :
    (indexedEquiInnerJoin spec left right).Pairwise
      fun r₁ r₂ => compareRows r₁ r₂ keys != .gt := by
  rw [indexedEquiInnerJoin_eq_joinRows spec left right hWidth hBounds,
      ← nestedLoopInnerJoin_eq_joinRows]
  unfold nestedLoopInnerJoin
  induction left with
  | nil => exact .nil
  | cons a as ih =>
    rw [List.pairwise_cons] at hSorted
    rcases hSorted with ⟨hHead, hTail⟩
    have haLen : a.length = spec.leftWidth := hWidth a List.mem_cons_self
    have hAsLen : ∀ x ∈ as, x.length = spec.leftWidth :=
      fun x hx => hWidth x (List.mem_cons_of_mem a hx)
    simp only [List.flatMap_cons]
    rw [List.pairwise_append]
    refine ⟨?_, ih hAsLen hTail, ?_⟩
    · rw [List.pairwise_map]
      apply List.Pairwise.imp (R := fun _ _ => True)
      · intro b₁ b₂ _
        rw [compareRows_append_left keys a a b₁ b₂
          (fun k hk => haLen ▸ hKeys k hk) (fun k hk => haLen ▸ hKeys k hk),
          compareRows_refl]
        decide
      · exact List.pairwise_iff_getElem.mpr fun _ _ _ _ _ => trivial
    · intro r₁ hr₁ r₂ hr₂
      simp only [List.mem_map, List.mem_filter] at hr₁
      rcases hr₁ with ⟨b₁, _, rfl⟩
      simp only [List.mem_flatMap, List.mem_map, List.mem_filter] at hr₂
      rcases hr₂ with ⟨a₂, ha₂, b₂, _, rfl⟩
      have ha₂Len : a₂.length = spec.leftWidth := hAsLen a₂ ha₂
      rw [compareRows_append_left keys a a₂ b₁ b₂
        (fun k hk => haLen ▸ hKeys k hk) (fun k hk => ha₂Len ▸ hKeys k hk)]
      exact hHead a₂ ha₂

end SummonDB.Physical
