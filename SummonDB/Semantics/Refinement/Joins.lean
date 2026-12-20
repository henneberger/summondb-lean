import SummonDB.Semantics.Refinement.Sets

namespace SummonDB

/-! ## 3. Join BagEq and SetEq congruence laws -/

private theorem extend_congr {R : Table → Table → Prop}
    (hrefl : ∀ t, R t t)
    (hmap : ∀ f {t₁ t₂}, R t₁ t₂ → R (t₁.map f) (t₂.map f))
    (hnil : ∀ {t₁ t₂}, R t₁ t₂ → (t₁ = [] ↔ t₂ = []))
    (a : Row) (w : Option Nat) {h₁ h₂ : Table} (h : R h₁ h₂) :
    R (extend a w h₁) (extend a w h₂) := by
  cases w with
  | none => exact hmap (a ++ ·) h
  | some n =>
    cases h₁ with
    | nil =>
      rw [(hnil h).mp rfl]
      exact hrefl _
    | cons x xs =>
      cases h₂ with
      | nil => cases (hnil h).mpr rfl
      | cons y ys => exact hmap (a ++ ·) h

theorem extend_bag_congr (a : Row) (w : Option Nat) {h₁ h₂ : Table} (h : BagEq h₁ h₂) :
    BagEq (extend a w h₁) (extend a w h₂) :=
  extend_congr BagEq.refl BagEq.map BagEq.nil_iff a w h

theorem extend_set_congr (a : Row) (w : Option Nat) {h₁ h₂ : Table} (h : SetEq h₁ h₂) :
    SetEq (extend a w h₁) (extend a w h₂) :=
  extend_congr SetEq.refl SetEq.map SetEq.nil_iff a w h

private theorem hits_isEmpty_eq (p : Pred) {r₁ r₂ : Table} (hr : SetEq r₁ r₂) (a : Row) :
    (r₁.filter (fun b => test p (a ++ b))).isEmpty =
    (r₂.filter (fun b => test p (a ++ b))).isEmpty :=
  (SetEq.filter (fun b => test p (a ++ b)) hr).isEmpty_eq

private theorem unmatched_filter_eq (p : Pred) {l₁ l₂ : Table} (hl : SetEq l₁ l₂) :
    (fun b => !(l₁.any fun a => test p (a ++ b))) =
    (fun b => !(l₂.any fun a => test p (a ++ b))) := by
  funext b
  rw [SetEq.any_eq _ hl]

/-- Semijoin preserves `BagEq` on the left even when the right side only satisfies `SetEq`. -/
theorem joinRows_semi_right_set (p : Pred) {l₁ l₂ r₁ r₂ : Table}
    (hl : BagEq l₁ l₂) (hr : SetEq r₁ r₂) :
    BagEq (joinRows .semi p l₁ r₁ none) (joinRows .semi p l₂ r₂ none) := by
  simp only [joinRows, limitRows, hits_isEmpty_eq p hr]
  exact BagEq.filter _ hl

/-- Antijoin preserves `BagEq` on the left even when the right side only satisfies `SetEq`. -/
theorem joinRows_anti_right_set (p : Pred) {l₁ l₂ r₁ r₂ : Table}
    (hl : BagEq l₁ l₂) (hr : SetEq r₁ r₂) :
    BagEq (joinRows .anti p l₁ r₁ none) (joinRows .anti p l₂ r₂ none) := by
  simp only [joinRows, limitRows, hits_isEmpty_eq p hr]
  exact BagEq.filter _ hl

theorem joinRows_bag_congr (k : JoinKind) (p : Pred) {l₁ l₂ r₁ r₂ : Table}
    (hl : BagEq l₁ l₂) (hr : BagEq r₁ r₂) :
    BagEq (joinRows k p l₁ r₁ none) (joinRows k p l₂ r₂ none) := by
  cases k with
  | inner =>
    simp only [joinRows]
    apply BagEq.filter (test p)
    exact BagEq.flatMap_congr hl (fun a _ => BagEq.map (a ++ ·) hr)
  | semi => exact joinRows_semi_right_set p hl hr.toSetEq
  | anti => exact joinRows_anti_right_set p hl hr.toSetEq
  | left w =>
    simp only [joinRows, limitRows]
    exact BagEq.flatMap_congr hl (fun a _ => extend_bag_congr a (some w) (BagEq.filter _ hr))
  | right w =>
    simp only [joinRows, limitRows]
    apply BagEq.append
    · exact BagEq.flatMap_congr hl (fun a _ => extend_bag_congr a none (BagEq.filter _ hr))
    · apply BagEq.map
      rw [unmatched_filter_eq p hl.toSetEq]
      exact BagEq.filter _ hr
  | full u v =>
    simp only [joinRows, limitRows]
    apply BagEq.append
    · exact BagEq.flatMap_congr hl (fun a _ => extend_bag_congr a (some v) (BagEq.filter _ hr))
    · apply BagEq.map
      rw [unmatched_filter_eq p hl.toSetEq]
      exact BagEq.filter _ hr

theorem joinRows_set_congr (k : JoinKind) (p : Pred) {l₁ l₂ r₁ r₂ : Table}
    (hl : SetEq l₁ l₂) (hr : SetEq r₁ r₂) :
    SetEq (joinRows k p l₁ r₁ none) (joinRows k p l₂ r₂ none) := by
  cases k with
  | inner =>
    simp only [joinRows]
    apply SetEq.filter (test p)
    exact SetEq.flatMap_congr hl (fun a _ => SetEq.map (a ++ ·) hr)
  | semi =>
    simp only [joinRows, limitRows, hits_isEmpty_eq p hr]
    exact SetEq.filter _ hl
  | anti =>
    simp only [joinRows, limitRows, hits_isEmpty_eq p hr]
    exact SetEq.filter _ hl
  | left w =>
    simp only [joinRows, limitRows]
    exact SetEq.flatMap_congr hl (fun a _ => extend_set_congr a (some w) (SetEq.filter _ hr))
  | right w =>
    simp only [joinRows, limitRows]
    apply SetEq.append
    · exact SetEq.flatMap_congr hl (fun a _ => extend_set_congr a none (SetEq.filter _ hr))
    · apply SetEq.map
      rw [unmatched_filter_eq p hl]
      exact SetEq.filter _ hr
  | full u v =>
    simp only [joinRows, limitRows]
    apply SetEq.append
    · exact SetEq.flatMap_congr hl (fun a _ => extend_set_congr a (some v) (SetEq.filter _ hr))
    · apply SetEq.map
      rw [unmatched_filter_eq p hl]
      exact SetEq.filter _ hr

/-- Correlate preserves `BagEq` on the outer (left) input even when `fetch` is bounded. -/
theorem correlate_left_bag_congr (k : JoinKind) (p : Pred) (fetch : Option Nat)
    {l₁ l₂ : Table} (r : Table) (hl : BagEq l₁ l₂) :
    BagEq (joinRows k p l₁ r fetch) (joinRows k p l₂ r fetch) := by
  cases k with
  | inner =>
    cases fetch with
    | none => exact joinRows_bag_congr .inner p hl (BagEq.refl r)
    | some n =>
      simp only [joinRows]
      exact BagEq.flatMap_left _ hl
  | semi =>
    simp only [joinRows]
    exact BagEq.filter _ hl
  | anti =>
    simp only [joinRows]
    exact BagEq.filter _ hl
  | left w =>
    simp only [joinRows]
    exact BagEq.flatMap_left _ hl
  | right w =>
    simp only [joinRows]
    apply BagEq.append
    · exact BagEq.flatMap_left _ hl
    · apply BagEq.map
      rw [unmatched_filter_eq p hl.toSetEq]
      exact BagEq.refl _
  | full u v =>
    simp only [joinRows]
    apply BagEq.append
    · exact BagEq.flatMap_left _ hl
    · apply BagEq.map
      rw [unmatched_filter_eq p hl.toSetEq]
      exact BagEq.refl _

end SummonDB
