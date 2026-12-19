import SummonDB.Semantics.Refinement.Joins
import SummonDB.Semantics.Refinement.Aggregates

namespace SummonDB

/-! ## 5. TableModify, Sort, Uncollect, and Bounded Recursion laws -/

/-- `updateRows` depends only on the multiset of `input`, yielding exact output equality! -/
theorem updateRows_bag_right_exact (p : Row → Bool) (f : Row → Row) (old : Table)
    {in₁ in₂ : Table} (h : BagEq in₁ in₂) :
    updateRows p f old in₁ = updateRows p f old in₂ := by
  induction old generalizing in₁ in₂ with
  | nil => rfl
  | cons r rs ih =>
    simp only [updateRows, h.contains_eq r]
    cases in₂.contains r
    · simp [ih h]
    · simp [ih (h.erase r)]

theorem Modification.run_bag_congr (op : Modification) (old : Table)
    {in₁ in₂ : Table} (h : BagEq in₁ in₂) :
    BagEq (op.run old in₁) (op.run old in₂) := by
  cases op with
  | insert => exact BagEq.append (BagEq.refl old) h
  | delete => exact matchBag_bag_congr false (BagEq.refl old) h
  | update p es =>
    rw [Modification.run, Modification.run, updateRows_bag_right_exact (test p) (project es) old h]
    exact BagEq.refl _

theorem orderRows_bag_congr (keys : List SortKey) {t₁ t₂ : Table} (h : BagEq t₁ t₂) :
    BagEq (orderRows keys t₁) (orderRows keys t₂) :=
  (orderRows_perm keys t₁).trans (h.trans (orderRows_perm keys t₂).symm)

theorem orderRows_set_congr (keys : List SortKey) {t₁ t₂ : Table} (h : SetEq t₁ t₂) :
    SetEq (orderRows keys t₁) (orderRows keys t₂) :=
  (BagEq.toSetEq (orderRows_perm keys t₁)).trans (h.trans (BagEq.toSetEq (orderRows_perm keys t₂)).symm)

theorem uncollect_bag_congr (c : Nat) (b : Bool) {t₁ t₂ : Table} (h : BagEq t₁ t₂) :
    BagEq (t₁.flatMap (unnest c b)) (t₂.flatMap (unnest c b)) :=
  BagEq.flatMap_left (unnest c b) h

theorem uncollect_set_congr (c : Nat) (b : Bool) {t₁ t₂ : Table} (h : SetEq t₁ t₂) :
    SetEq (t₁.flatMap (unnest c b)) (t₂.flatMap (unnest c b)) :=
  SetEq.flatMap_congr h (fun _ _ => SetEq.refl _)

theorem iterateRows_bag_congr (all : Bool) (limit : Nat)
    {seed₁ seed₂ : Table} (hseed : BagEq seed₁ seed₂)
    {adv₁ adv₂ : Table → Table}
    (hadv : ∀ {d₁ d₂ : Table}, BagEq d₁ d₂ → BagEq (adv₁ d₁) (adv₂ d₂)) :
    BagEq (iterateRows all limit seed₁ adv₁) (iterateRows all limit seed₂ adv₂) := by
  unfold iterateRows
  have hgo : ∀ (n : Nat) {a₁ a₂ d₁ d₂ : Table},
      BagEq a₁ a₂ → BagEq d₁ d₂ →
      BagEq (iterateRows.go all adv₁ a₁ d₁ n) (iterateRows.go all adv₂ a₂ d₂ n) := by
    intro n
    induction n with
    | zero =>
      intro a₁ a₂ _ _ ha _
      exact ha
    | succ n ih =>
      intro a₁ a₂ d₁ d₂ ha hd
      unfold iterateRows.go
      rw [hd.isEmpty_eq]
      split
      · exact ha
      · have hnext : BagEq (adv₁ d₁) (adv₂ d₂) := hadv hd
        have hfresh : BagEq
            (if all then adv₁ d₁ else (adv₁ d₁).eraseDups.filter (!a₁.contains ·))
            (if all then adv₂ d₂ else (adv₂ d₂).eraseDups.filter (!a₂.contains ·)) := by
          cases all
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hpred : (fun x => !a₁.contains x) = (fun x => !a₂.contains x) := by
              funext x; rw [ha.contains_eq x]
            rw [hpred]
            exact BagEq.filter _ hnext.eraseDups
          · exact hnext
        exact ih (BagEq.append ha hfresh) hfresh
  have hinit : BagEq (if all then seed₁ else seed₁.eraseDups)
                     (if all then seed₂ else seed₂.eraseDups) := by
    cases all
    · exact hseed.eraseDups
    · exact hseed
  exact hgo limit hinit hinit

theorem Iteration.run_bag_congr (spec : Iteration) {s₁ s₂ l₁ l₂ : Table}
    (hs : BagEq s₁ s₂) (hl : BagEq l₁ l₂) :
    BagEq (spec.run s₁ l₁) (spec.run s₂ l₂) := by
  unfold Iteration.run
  apply iterateRows_bag_congr spec.all spec.limit hs
  intro d₁ d₂ hd
  exact BagEq.map (SummonDB.project spec.project) (joinRows_bag_congr .inner spec.condition hd hl)

end SummonDB
