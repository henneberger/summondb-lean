import SummonDB.Semantics.Predicates
import SummonDB.Semantics.Evaluation
import Mathlib.Data.Rat.Lemmas

namespace SummonDB.Storage

/-! ## Ordering laws for `Cell.compare?` -/

/-- Decidable `≤` relation derived from `Cell.compare?`. Returns `false` for
NULLs, non-comparable cells, and mismatched scalar types. -/
def cellLe (x y : Cell) : Bool :=
  match x.compare? y with
  | some o => o.isLE
  | none => false

/-- Decidable `>` relation derived from `Cell.compare?`. -/
def cellGt (x y : Cell) : Bool :=
  x.compare? y == some .gt

/-- Decidable `<` relation derived from `Cell.compare?`. -/
def cellLt (x y : Cell) : Bool :=
  x.compare? y == some .lt

/-- Two cells are comparable when `Cell.compare?` returns `some _`. -/
def cellComparable (x y : Cell) : Bool :=
  (x.compare? y).isSome

private theorem ratCompare_swap (a b : ℚ) :
    (if b < a then Ordering.lt else if b = a then .eq else .gt) =
      (if a < b then Ordering.lt else if a = b then .eq else .gt).swap := by
  rcases lt_trichotomy a b with h | rfl | h
  · have h1 : ¬ b < a := not_lt_of_gt h
    have h2 : b ≠ a := ne_of_gt h
    simp [h, h1, h2, Ordering.swap]
  · simp [Ordering.swap]
  · have h1 : ¬ a < b := not_lt_of_gt h
    have h2 : a ≠ b := ne_of_gt h
    simp [h, h1, h2, Ordering.swap]

private theorem ratCompare_isLE_iff (a b : ℚ) :
    (if a < b then Ordering.lt else if a = b then .eq else .gt).isLE = true ↔ a ≤ b := by
  rcases lt_trichotomy a b with h | rfl | h
  · simp [h, le_of_lt h, Ordering.isLE]
  · simp [Ordering.isLE]
  · have h1 : ¬ a < b := not_lt_of_gt h
    have h2 : a ≠ b := ne_of_gt h
    have h3 : ¬ a ≤ b := not_le_of_gt h
    simp [h1, h2, h3, Ordering.isLE]

private theorem ratCompare_gt_iff (a b : ℚ) :
    ((if a < b then Ordering.lt else if a = b then .eq else .gt) == .gt) = true ↔ b < a := by
  rcases lt_trichotomy a b with h | rfl | h
  · have h1 : ¬ b < a := not_lt_of_gt h
    simp [h, h1]
  · simp
  · have h1 : ¬ a < b := not_lt_of_gt h
    have h2 : a ≠ b := ne_of_gt h
    simp [h, h1, h2]

private theorem ord_swap_eq {α : Type} [Ord α] [Std.OrientedOrd α] (a b : α) :
    compare b a = (compare a b).swap :=
  Std.OrientedOrd.eq_swap

private theorem ord_not_gt_of_le_of_not_gt {α : Type} [Ord α] [Std.TransOrd α]
    {a b c : α}
    (hab : (compare a b).isLE = true)
    (hbc : (compare b c == .gt) = false) :
    (compare a c == .gt) = false := by
  have hbc_le : (compare b c).isLE = true := by
    cases h : compare b c <;> simp_all [Ordering.isLE]
  have hac_le := Std.TransOrd.isLE_trans hab hbc_le
  cases h : compare a c <;> simp_all [Ordering.isLE]

private theorem ord_gt_of_le_of_gt {α : Type} [Ord α] [Std.TransOrd α]
    {a b c : α}
    (hba : (compare b a).isLE = true)
    (hbc : (compare b c == .gt) = true) :
    (compare a c == .gt) = true := by
  cases hac : compare a c with
  | gt => rfl
  | lt | eq =>
    have hac_le : (compare a c).isLE = true := by simp [hac, Ordering.isLE]
    have hbc_le := Std.TransOrd.isLE_trans hba hac_le
    cases h : compare b c <;> simp_all [Ordering.isLE]

private theorem ord_not_gt_of_not_gt_of_le {α : Type} [Ord α] [Std.TransOrd α]
    {a b c : α}
    (hcb : (compare c b == .gt) = false)
    (hba : (compare b a).isLE = true) :
    (compare c a == .gt) = false := by
  have hcb_le : (compare c b).isLE = true := by
    cases h : compare c b <;> simp_all [Ordering.isLE]
  have hca_le := Std.TransOrd.isLE_trans hcb_le hba
  cases h : compare c a <;> simp_all [Ordering.isLE]

private theorem ord_gt_of_gt_of_le {α : Type} [Ord α] [Std.TransOrd α]
    {a b c : α}
    (hcb : (compare c b == .gt) = true)
    (hab : (compare a b).isLE = true) :
    (compare c a == .gt) = true := by
  cases hca : compare c a with
  | gt => rfl
  | lt | eq =>
    have hca_le : (compare c a).isLE = true := by simp [hca, Ordering.isLE]
    have hcb_le := Std.TransOrd.isLE_trans hca_le hab
    cases h : compare c b <;> simp_all [Ordering.isLE]

private theorem ord_antisymm {α : Type} [Ord α] [Std.OrientedOrd α] [Std.LawfulEqOrd α]
    {a b : α}
    (hab : (compare a b).isLE = true)
    (hba : (compare b a).isLE = true) :
    a = b := by
  have hswap : compare b a = (compare a b).swap := Std.OrientedOrd.eq_swap
  cases h : compare a b with
  | lt =>
    rw [h] at hswap
    simp [hswap, Ordering.swap, Ordering.isLE] at hba
  | eq =>
    exact Std.LawfulEqOrd.eq_of_compare h
  | gt =>
    simp [h, Ordering.isLE] at hab

theorem cell_compare?_swap (x y : Cell) :
    y.compare? x = (x.compare? y).map Ordering.swap := by
  cases x with
  | scalar ax =>
    cases y with
    | scalar ay =>
      cases ax <;> cases ay <;> simp [Cell.compare?]
      · exact ratCompare_swap _ _
      · exact ord_swap_eq _ _
      · exact ord_swap_eq _ _
      · exact ord_swap_eq _ _
      · exact ord_swap_eq _ _
      · exact ord_swap_eq _ _
      · exact ord_swap_eq _ _
    | array _ | record _ | map _ =>
      cases ax <;> rfl
  | array _ | record _ | map _ =>
    cases y with
    | scalar ay => cases ay <;> rfl
    | array _ | record _ | map _ => rfl

@[simp] theorem cellLe_null_left (y : Cell) : cellLe .null y = false := by
  cases y with
  | scalar ay => cases ay <;> rfl
  | array _ | record _ | map _ => rfl

@[simp] theorem cellLe_null_right (x : Cell) : cellLe x .null = false := by
  cases x with
  | scalar ax => cases ax <;> rfl
  | array _ | record _ | map _ => rfl

@[simp] theorem cellGt_null_left (y : Cell) : cellGt .null y = false := by
  cases y with
  | scalar ay => cases ay <;> rfl
  | array _ | record _ | map _ => rfl

@[simp] theorem cellGt_null_right (x : Cell) : cellGt x .null = false := by
  cases x with
  | scalar ax => cases ax <;> rfl
  | array _ | record _ | map _ => rfl

theorem ne_null_of_cellLe_left {x y : Cell} (h : cellLe x y = true) : x ≠ .null := by
  rintro rfl; simp at h

theorem ne_null_of_cellLe_right {x y : Cell} (h : cellLe x y = true) : y ≠ .null := by
  rintro rfl; simp at h

theorem cellLe_refl_of_compare? {x y : Cell} {o : Ordering} (h : x.compare? y = some o) :
    cellLe x x = true := by
  cases x with
  | scalar ax =>
    cases y with
    | scalar ay =>
      cases ax <;> cases ay <;> simp [Cell.compare?] at h <;>
        simp [cellLe, Cell.compare?, Ordering.isLE, Std.ReflOrd.compare_self]
    | array _ | record _ | map _ => cases ax <;> simp [Cell.compare?] at h
  | array _ | record _ | map _ => cases y <;> simp [Cell.compare?] at h

theorem cellLe_trans {x y z : Cell} (hxy : cellLe x y = true) (hyz : cellLe y z = true) :
    cellLe x z = true := by
  cases x with
  | scalar ax =>
    cases y with
    | scalar ay =>
      cases z with
      | scalar az =>
        cases ax <;> cases ay <;> cases az <;>
          simp only [cellLe, Cell.compare?] at hxy hyz ⊢
        all_goals try exact False.elim (Bool.false_ne_true hxy)
        all_goals try exact False.elim (Bool.false_ne_true hyz)
        · exact (ratCompare_isLE_iff _ _).2
            (_root_.le_trans ((ratCompare_isLE_iff _ _).1 hxy) ((ratCompare_isLE_iff _ _).1 hyz))
        · exact Std.TransOrd.isLE_trans hxy hyz
        · exact Std.TransOrd.isLE_trans hxy hyz
        · exact Std.TransOrd.isLE_trans hxy hyz
        · exact Std.TransOrd.isLE_trans hxy hyz
        · exact Std.TransOrd.isLE_trans hxy hyz
        · exact Std.TransOrd.isLE_trans hxy hyz
      | array _ | record _ | map _ =>
        cases ay <;> simp [cellLe, Cell.compare?] at hyz
    | array _ | record _ | map _ =>
      cases ax <;> simp [cellLe, Cell.compare?] at hxy
  | array _ | record _ | map _ =>
    cases y <;> simp [cellLe, Cell.compare?] at hxy

theorem cellLe_antisymm {x y : Cell} (hxy : cellLe x y = true) (hyx : cellLe y x = true) :
    x = y := by
  cases x with
  | scalar ax =>
    cases y with
    | scalar ay =>
      cases ax <;> cases ay <;>
        simp only [cellLe, Cell.compare?] at hxy hyx
      all_goals try exact False.elim (Bool.false_ne_true hxy)
      · congr 2
        exact _root_.le_antisymm ((ratCompare_isLE_iff _ _).1 hxy) ((ratCompare_isLE_iff _ _).1 hyx)
      · congr 2; exact ord_antisymm hxy hyx
      · congr 2; exact ord_antisymm hxy hyx
      · congr 2; exact ord_antisymm hxy hyx
      · congr 2; exact ord_antisymm hxy hyx
      · congr 2; exact ord_antisymm hxy hyx
      · congr 2; exact ord_antisymm hxy hyx
    | array _ | record _ | map _ =>
      cases ax <;> simp [cellLe, Cell.compare?] at hxy
  | array _ | record _ | map _ =>
    cases y <;> simp [cellLe, Cell.compare?] at hxy

theorem not_cellGt_of_cellLe_of_not_cellGt {x y z : Cell}
    (hxy : cellLe x y = true) (hyz : cellGt y z = false) :
    cellGt x z = false := by
  cases x with
  | scalar ax =>
    cases y with
    | scalar ay =>
      cases z with
      | scalar az =>
        cases ax <;> cases ay <;> cases az <;>
          simp only [cellLe, cellGt, Cell.compare?] at hxy hyz ⊢
        all_goals try exact False.elim (Bool.false_ne_true hxy)
        all_goals try rfl
        · rename_i a b c
          have h1 := (ratCompare_isLE_iff a b).1 hxy
          have h2 : ¬ (c < b) := by
            intro hlt
            have htrue := (ratCompare_gt_iff b c).2 hlt
            simp [htrue] at hyz
          have h3 : ¬ (c < a) := fun hlt => h2 (lt_of_lt_of_le hlt h1)
          cases hgt : ((if a < c then Ordering.lt else if a = c then .eq else .gt) == .gt)
          · simpa using hgt
          · exact False.elim (h3 ((ratCompare_gt_iff a c).1 hgt))
        · simpa using ord_not_gt_of_le_of_not_gt hxy (by simpa using hyz)
        · simpa using ord_not_gt_of_le_of_not_gt hxy (by simpa using hyz)
        · simpa using ord_not_gt_of_le_of_not_gt hxy (by simpa using hyz)
        · simpa using ord_not_gt_of_le_of_not_gt hxy (by simpa using hyz)
        · simpa using ord_not_gt_of_le_of_not_gt hxy (by simpa using hyz)
        · simpa using ord_not_gt_of_le_of_not_gt hxy (by simpa using hyz)
      | array _ | record _ | map _ =>
        cases ax <;> rfl
    | array _ | record _ | map _ =>
      cases ax <;> simp [cellLe, Cell.compare?] at hxy
  | array _ | record _ | map _ =>
    cases y <;> simp [cellLe, Cell.compare?] at hxy

theorem cellGt_of_cellLe_of_cellGt {x y z : Cell}
    (hyx : cellLe y x = true) (hyz : cellGt y z = true) :
    cellGt x z = true := by
  cases x with
  | scalar ax =>
    cases y with
    | scalar ay =>
      cases z with
      | scalar az =>
        cases ax <;> cases ay <;> cases az <;>
          simp only [cellLe, cellGt, Cell.compare?] at hyx hyz ⊢
        all_goals try exact False.elim (Bool.false_ne_true hyx)
        all_goals try exact False.elim (Bool.false_ne_true hyz)
        · rename_i a b c
          have h1 := (ratCompare_isLE_iff b a).1 hyx
          have h2 := (ratCompare_gt_iff b c).1 (by simpa using hyz)
          simpa using (ratCompare_gt_iff a c).2 (lt_of_lt_of_le h2 h1)
        · simpa using ord_gt_of_le_of_gt hyx (by simpa using hyz)
        · simpa using ord_gt_of_le_of_gt hyx (by simpa using hyz)
        · simpa using ord_gt_of_le_of_gt hyx (by simpa using hyz)
        · simpa using ord_gt_of_le_of_gt hyx (by simpa using hyz)
        · simpa using ord_gt_of_le_of_gt hyx (by simpa using hyz)
        · simpa using ord_gt_of_le_of_gt hyx (by simpa using hyz)
      | array _ | record _ | map _ =>
        cases ay <;> simp [cellGt, Cell.compare?] at hyz
    | array _ | record _ | map _ =>
      cases ax <;> simp [cellLe, Cell.compare?] at hyx
  | array _ | record _ | map _ =>
    cases y <;> simp [cellLe, Cell.compare?] at hyx

theorem not_cellGt_of_not_cellGt_of_cellLe {x y z : Cell}
    (hzy : cellGt z y = false) (hyx : cellLe y x = true) :
    cellGt z x = false := by
  cases x with
  | scalar ax =>
    cases y with
    | scalar ay =>
      cases z with
      | scalar az =>
        cases ax <;> cases ay <;> cases az <;>
          simp only [cellLe, cellGt, Cell.compare?] at hzy hyx ⊢
        all_goals try exact False.elim (Bool.false_ne_true hyx)
        all_goals try rfl
        · rename_i a b c
          have h1 := (ratCompare_isLE_iff b a).1 hyx
          have h2 : ¬ (b < c) := by
            intro hlt
            have htrue := (ratCompare_gt_iff c b).2 hlt
            simp [htrue] at hzy
          have h3 : ¬ (a < c) := fun hlt => h2 (lt_of_le_of_lt h1 hlt)
          cases hgt : ((if c < a then Ordering.lt else if c = a then .eq else .gt) == .gt)
          · simpa using hgt
          · exact False.elim (h3 ((ratCompare_gt_iff c a).1 hgt))
        · simpa using ord_not_gt_of_not_gt_of_le (by simpa using hzy) hyx
        · simpa using ord_not_gt_of_not_gt_of_le (by simpa using hzy) hyx
        · simpa using ord_not_gt_of_not_gt_of_le (by simpa using hzy) hyx
        · simpa using ord_not_gt_of_not_gt_of_le (by simpa using hzy) hyx
        · simpa using ord_not_gt_of_not_gt_of_le (by simpa using hzy) hyx
        · simpa using ord_not_gt_of_not_gt_of_le (by simpa using hzy) hyx
      | array _ | record _ | map _ =>
        cases ax <;> rfl
    | array _ | record _ | map _ =>
      cases ax <;> simp [cellLe, Cell.compare?] at hyx
  | array _ | record _ | map _ =>
    cases y <;> simp [cellLe, Cell.compare?] at hyx

theorem cellGt_of_cellGt_of_cellLe {x y z : Cell}
    (hzy : cellGt z y = true) (hxy : cellLe x y = true) :
    cellGt z x = true := by
  cases x with
  | scalar ax =>
    cases y with
    | scalar ay =>
      cases z with
      | scalar az =>
        cases ax <;> cases ay <;> cases az <;>
          simp only [cellLe, cellGt, Cell.compare?] at hzy hxy ⊢
        all_goals try exact False.elim (Bool.false_ne_true hxy)
        all_goals try exact False.elim (Bool.false_ne_true hzy)
        · rename_i a b c
          have h1 := (ratCompare_isLE_iff a b).1 hxy
          have h2 := (ratCompare_gt_iff c b).1 (by simpa using hzy)
          simpa using (ratCompare_gt_iff c a).2 (lt_of_le_of_lt h1 h2)
        · simpa using ord_gt_of_gt_of_le (by simpa using hzy) hxy
        · simpa using ord_gt_of_gt_of_le (by simpa using hzy) hxy
        · simpa using ord_gt_of_gt_of_le (by simpa using hzy) hxy
        · simpa using ord_gt_of_gt_of_le (by simpa using hzy) hxy
        · simpa using ord_gt_of_gt_of_le (by simpa using hzy) hxy
        · simpa using ord_gt_of_gt_of_le (by simpa using hzy) hxy
      | array _ | record _ | map _ =>
        cases ay <;> simp [cellGt, Cell.compare?] at hzy
    | array _ | record _ | map _ =>
      cases ax <;> simp [cellLe, Cell.compare?] at hxy
  | array _ | record _ | map _ =>
    cases y <;> simp [cellLe, Cell.compare?] at hxy

theorem cellLe_of_compare?_gt {x y : Cell} (h : x.compare? y = some .gt) :
    cellLe y x = true := by
  have hswap := cell_compare?_swap x y
  rw [h] at hswap
  simp [cellLe, hswap, Ordering.swap, Ordering.isLE]

theorem cellLe_of_compare?_lt {x y : Cell} (h : x.compare? y = some .lt) :
    cellLe x y = true := by
  simp [cellLe, h, Ordering.isLE]

theorem cellLe_of_compare?_eq {x y : Cell} (h : x.compare? y = some .eq) :
    cellLe x y = true := by
  simp [cellLe, h, Ordering.isLE]

theorem cellLe_symm_of_compare?_eq {x y : Cell} (h : x.compare? y = some .eq) :
    cellLe y x = true := by
  have hswap := cell_compare?_swap x y
  rw [h] at hswap
  simp [cellLe, hswap, Ordering.swap, Ordering.isLE]

/-! ## Bridge between `cellGt` and `SummonDB.Pred.eval` / `test` -/

theorem accept_eq_true_iff (t : Truth) :
    Truth.accept t = true ↔ t = some true := by
  rcases t with _ | (_ | _) <;> decide

theorem accept_or (p q : Truth) :
    Truth.accept (Truth.or p q) = (Truth.accept p || Truth.accept q) := by
  rcases p with _ | (_ | _) <;> rcases q with _ | (_ | _) <;> rfl

theorem test_or (a b : Pred) (r : Row) :
    test (.or a b) r = (test a r || test b r) := by
  simp [test, Pred.eval, accept_or]

theorem test_gt (r : Row) (a b : Expr) :
    test (.gt a b) r = cellGt (a.eval r) (b.eval r) := by
  unfold test Pred.eval Cell.sqlGt cellGt Truth.accept
  cases h : (a.eval r).compare? (b.eval r) with
  | none => rfl
  | some o => cases o <;> rfl

theorem eval_gt_eq_some_true_iff (r : Row) (a b : Expr) :
    (Pred.gt a b).eval r = some true ↔ cellGt (a.eval r) (b.eval r) = true := by
  rw [← accept_eq_true_iff, ← test, test_gt]

theorem test_neg_of_test_true {p : Pred} {r : Row} (h : test p r = true) :
    test (.neg p) r = false := by
  have hev : p.eval r = some true := (accept_eq_true_iff _).1 h
  simp [test, Pred.eval, hev, Truth.neg, Truth.accept]

end SummonDB.Storage
