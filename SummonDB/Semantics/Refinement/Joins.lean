import SummonDB.Semantics.Refinement.Sets

namespace SummonDB

/-! ## 3. Join BagEq and SetEq congruence laws -/

theorem extend_bag_congr (a : Row) (w : Option Nat) {h₁ h₂ : Table} (h : BagEq h₁ h₂) :
    BagEq (extend a w h₁) (extend a w h₂) := by
  cases w with
  | none =>
    simp only [extend]
    exact BagEq.map (a ++ ·) h
  | some n =>
    cases h₁ with
    | nil =>
      have h₂_nil : h₂ = [] := (BagEq.nil_iff h).mp rfl
      subst h₂_nil
      exact BagEq.refl _
    | cons x xs =>
      cases h₂ with
      | nil =>
        have h₁_nil : x :: xs = [] := (BagEq.nil_iff h).mpr rfl
        cases h₁_nil
      | cons y ys =>
        simp only [extend]
        exact BagEq.map (a ++ ·) h

theorem extend_set_congr (a : Row) (w : Option Nat) {h₁ h₂ : Table} (h : SetEq h₁ h₂) :
    SetEq (extend a w h₁) (extend a w h₂) := by
  cases w with
  | none =>
    simp only [extend]
    exact SetEq.map (a ++ ·) h
  | some n =>
    cases h₁ with
    | nil =>
      have h₂_nil : h₂ = [] := (SetEq.nil_iff h).mp rfl
      subst h₂_nil
      exact SetEq.refl _
    | cons x xs =>
      cases h₂ with
      | nil =>
        have h₁_nil : x :: xs = [] := (SetEq.nil_iff h).mpr rfl
        cases h₁_nil
      | cons y ys =>
        simp only [extend]
        exact SetEq.map (a ++ ·) h

theorem joinRows_bag_congr (k : JoinKind) (p : Pred) {l₁ l₂ r₁ r₂ : Table}
    (hl : BagEq l₁ l₂) (hr : BagEq r₁ r₂) :
    BagEq (joinRows k p l₁ r₁ none) (joinRows k p l₂ r₂ none) := by
  cases k with
  | inner =>
    simp only [joinRows]
    apply BagEq.filter (test p)
    exact BagEq.flatMap_congr hl (fun a _ => BagEq.map (a ++ ·) hr)
  | semi =>
    simp only [joinRows, limitRows]
    have hpred : ∀ a,
        (!(r₁.filter (fun b => test p (a ++ b))).isEmpty) =
        (!(r₂.filter (fun b => test p (a ++ b))).isEmpty) := by
      intro a
      rw [(BagEq.filter (fun b => test p (a ++ b)) hr).isEmpty_eq]
    have hfun : (fun a => !(r₁.filter (fun b => test p (a ++ b))).isEmpty) =
                (fun a => !(r₂.filter (fun b => test p (a ++ b))).isEmpty) :=
      funext hpred
    rw [hfun]
    exact BagEq.filter _ hl
  | anti =>
    simp only [joinRows, limitRows]
    have hpred : ∀ a,
        (r₁.filter (fun b => test p (a ++ b))).isEmpty =
        (r₂.filter (fun b => test p (a ++ b))).isEmpty := by
      intro a
      exact (BagEq.filter (fun b => test p (a ++ b)) hr).isEmpty_eq
    have hfun : (fun a => (r₁.filter (fun b => test p (a ++ b))).isEmpty) =
                (fun a => (r₂.filter (fun b => test p (a ++ b))).isEmpty) :=
      funext hpred
    rw [hfun]
    exact BagEq.filter _ hl
  | left w =>
    simp only [joinRows, limitRows]
    exact BagEq.flatMap_congr hl (fun a _ => extend_bag_congr a (some w) (BagEq.filter _ hr))
  | right w =>
    simp only [joinRows, limitRows]
    apply BagEq.append
    · exact BagEq.flatMap_congr hl (fun a _ => extend_bag_congr a none (BagEq.filter _ hr))
    · apply BagEq.map
      have hpred : (fun b => !(l₁.any fun a => test p (a ++ b))) =
                   (fun b => !(l₂.any fun a => test p (a ++ b))) := by
        funext b
        rw [SetEq.any_eq _ hl.toSetEq]
      rw [hpred]
      exact BagEq.filter _ hr
  | full u v =>
    simp only [joinRows, limitRows]
    apply BagEq.append
    · exact BagEq.flatMap_congr hl (fun a _ => extend_bag_congr a (some v) (BagEq.filter _ hr))
    · apply BagEq.map
      have hpred : (fun b => !(l₁.any fun a => test p (a ++ b))) =
                   (fun b => !(l₂.any fun a => test p (a ++ b))) := by
        funext b
        rw [SetEq.any_eq _ hl.toSetEq]
      rw [hpred]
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
    simp only [joinRows, limitRows]
    have hfun : (fun a => !(r₁.filter (fun b => test p (a ++ b))).isEmpty) =
                (fun a => !(r₂.filter (fun b => test p (a ++ b))).isEmpty) := by
      funext a
      rw [(SetEq.filter (fun b => test p (a ++ b)) hr).isEmpty_eq]
    rw [hfun]
    exact SetEq.filter _ hl
  | anti =>
    simp only [joinRows, limitRows]
    have hfun : (fun a => (r₁.filter (fun b => test p (a ++ b))).isEmpty) =
                (fun a => (r₂.filter (fun b => test p (a ++ b))).isEmpty) := by
      funext a
      exact (SetEq.filter (fun b => test p (a ++ b)) hr).isEmpty_eq
    rw [hfun]
    exact SetEq.filter _ hl
  | left w =>
    simp only [joinRows, limitRows]
    exact SetEq.flatMap_congr hl (fun a _ => extend_set_congr a (some w) (SetEq.filter _ hr))
  | right w =>
    simp only [joinRows, limitRows]
    apply SetEq.append
    · exact SetEq.flatMap_congr hl (fun a _ => extend_set_congr a none (SetEq.filter _ hr))
    · apply SetEq.map
      have hfun : (fun b => !(l₁.any fun a => test p (a ++ b))) =
                  (fun b => !(l₂.any fun a => test p (a ++ b))) := by
        funext b
        rw [SetEq.any_eq _ hl]
      rw [hfun]
      exact SetEq.filter _ hr
  | full u v =>
    simp only [joinRows, limitRows]
    apply SetEq.append
    · exact SetEq.flatMap_congr hl (fun a _ => extend_set_congr a (some v) (SetEq.filter _ hr))
    · apply SetEq.map
      have hfun : (fun b => !(l₁.any fun a => test p (a ++ b))) =
                  (fun b => !(l₂.any fun a => test p (a ++ b))) := by
        funext b
        rw [SetEq.any_eq _ hl]
      rw [hfun]
      exact SetEq.filter _ hr

/-- Semijoin preserves `BagEq` on the left even when the right side only satisfies `SetEq`. -/
theorem joinRows_semi_right_set (p : Pred) {l₁ l₂ r₁ r₂ : Table}
    (hl : BagEq l₁ l₂) (hr : SetEq r₁ r₂) :
    BagEq (joinRows .semi p l₁ r₁ none) (joinRows .semi p l₂ r₂ none) := by
  simp only [joinRows, limitRows]
  have hfun : (fun a => !(r₁.filter (fun b => test p (a ++ b))).isEmpty) =
              (fun a => !(r₂.filter (fun b => test p (a ++ b))).isEmpty) := by
    funext a
    rw [(SetEq.filter (fun b => test p (a ++ b)) hr).isEmpty_eq]
  rw [hfun]
  exact BagEq.filter _ hl

/-- Antijoin preserves `BagEq` on the left even when the right side only satisfies `SetEq`. -/
theorem joinRows_anti_right_set (p : Pred) {l₁ l₂ r₁ r₂ : Table}
    (hl : BagEq l₁ l₂) (hr : SetEq r₁ r₂) :
    BagEq (joinRows .anti p l₁ r₁ none) (joinRows .anti p l₂ r₂ none) := by
  simp only [joinRows, limitRows]
  have hfun : (fun a => (r₁.filter (fun b => test p (a ++ b))).isEmpty) =
              (fun a => (r₂.filter (fun b => test p (a ++ b))).isEmpty) := by
    funext a
    exact (SetEq.filter (fun b => test p (a ++ b)) hr).isEmpty_eq
  rw [hfun]
  exact BagEq.filter _ hl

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
      have hfun : (fun b => !(l₁.any fun a => test p (a ++ b))) =
                  (fun b => !(l₂.any fun a => test p (a ++ b))) := by
        funext b
        rw [SetEq.any_eq _ hl.toSetEq]
      rw [hfun]
      exact BagEq.refl _
  | full u v =>
    simp only [joinRows]
    apply BagEq.append
    · exact BagEq.flatMap_left _ hl
    · apply BagEq.map
      have hfun : (fun b => !(l₁.any fun a => test p (a ++ b))) =
                  (fun b => !(l₂.any fun a => test p (a ++ b))) := by
        funext b
        rw [SetEq.any_eq _ hl.toSetEq]
      rw [hfun]
      exact BagEq.refl _

end SummonDB
