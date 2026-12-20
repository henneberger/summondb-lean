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

private theorem ord_swap_eq {α : Type} [Ord α] [Std.OrientedOrd α] (a b : α) :
    compare b a = (compare a b).swap :=
  Std.OrientedOrd.eq_swap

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
      all_goals exact ord_swap_eq _ _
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
        all_goals exact Std.TransOrd.isLE_trans hxy hyz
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
      all_goals (congr 2; exact ord_antisymm hxy hyx)
    | array _ | record _ | map _ =>
      cases ax <;> simp [cellLe, Cell.compare?] at hxy
  | array _ | record _ | map _ =>
    cases y <;> simp [cellLe, Cell.compare?] at hxy

private theorem compare?_isSome_symm {x y : Cell} (h : (x.compare? y).isSome = true) :
    (y.compare? x).isSome = true := by
  rw [cell_compare?_swap]
  cases hx : x.compare? y <;> simp [hx] at h ⊢

private theorem compare?_isSome_trans {x y z : Cell}
    (hxy : (x.compare? y).isSome = true) (hyz : (y.compare? z).isSome = true) :
    (x.compare? z).isSome = true := by
  cases x with
  | scalar ax =>
    cases y with
    | scalar ay =>
      cases z with
      | scalar az =>
        cases ax <;> cases ay <;> cases az <;> simp [Cell.compare?] at hxy hyz ⊢
      | array _ | record _ | map _ => cases ay <;> simp [Cell.compare?] at hyz
    | array _ | record _ | map _ => cases ax <;> simp [Cell.compare?] at hxy
  | array _ | record _ | map _ => cases y <;> simp [Cell.compare?] at hxy

private theorem compare?_isSome_of_cellLe {x y : Cell} (h : cellLe x y = true) :
    (x.compare? y).isSome = true := by
  unfold cellLe at h
  cases hc : x.compare? y <;> simp [hc] at h ⊢

private theorem compare?_isSome_of_cellGt {x y : Cell} (h : cellGt x y = true) :
    (x.compare? y).isSome = true := by
  unfold cellGt at h
  cases hc : x.compare? y <;> simp [hc] at h ⊢

private theorem cellLe_of_compare?_isSome_of_not_cellGt {x y : Cell}
    (h : (x.compare? y).isSome = true) (hng : cellGt x y = false) :
    cellLe x y = true := by
  unfold cellLe cellGt at *
  cases hc : x.compare? y with
  | none => simp [hc] at h
  | some o => cases o <;> simp [hc, Ordering.isLE] at hng ⊢

private theorem cellGt_eq_false_of_cellLe {x y : Cell} (h : cellLe x y = true) :
    cellGt x y = false := by
  unfold cellLe cellGt at *
  cases hc : x.compare? y with
  | none => simp [hc] at h
  | some o => cases o <;> simp [hc, Ordering.isLE] at h ⊢

theorem not_cellGt_of_cellLe_of_not_cellGt {x y z : Cell}
    (hxy : cellLe x y = true) (hyz : cellGt y z = false) :
    cellGt x z = false := by
  cases hc : y.compare? z with
  | none =>
    cases hxz : x.compare? z with
    | none => simp [cellGt, hxz]
    | some _ =>
      have hxz' : (x.compare? z).isSome = true := by simp [hxz]
      have hyz' := compare?_isSome_trans (compare?_isSome_symm (compare?_isSome_of_cellLe hxy)) hxz'
      simp [hc] at hyz'
  | some _ =>
    have hyz_le := cellLe_of_compare?_isSome_of_not_cellGt (by simp [hc]) hyz
    exact cellGt_eq_false_of_cellLe (cellLe_trans hxy hyz_le)

theorem cellGt_of_cellLe_of_cellGt {x y z : Cell}
    (hyx : cellLe y x = true) (hyz : cellGt y z = true) :
    cellGt x z = true := by
  have hxz_some := compare?_isSome_trans
    (compare?_isSome_symm (compare?_isSome_of_cellLe hyx))
    (compare?_isSome_of_cellGt hyz)
  cases hgt : cellGt x z with
  | true => rfl
  | false =>
    have hxz_le := cellLe_of_compare?_isSome_of_not_cellGt hxz_some hgt
    have := cellGt_eq_false_of_cellLe (cellLe_trans hyx hxz_le)
    simp [hyz] at this

theorem not_cellGt_of_not_cellGt_of_cellLe {x y z : Cell}
    (hzy : cellGt z y = false) (hyx : cellLe y x = true) :
    cellGt z x = false := by
  cases hc : z.compare? y with
  | none =>
    cases hzx : z.compare? x with
    | none => simp [cellGt, hzx]
    | some _ =>
      have hzx' : (z.compare? x).isSome = true := by simp [hzx]
      have hzy' := compare?_isSome_trans hzx' (compare?_isSome_symm (compare?_isSome_of_cellLe hyx))
      simp [hc] at hzy'
  | some _ =>
    have hzy_le := cellLe_of_compare?_isSome_of_not_cellGt (by simp [hc]) hzy
    exact cellGt_eq_false_of_cellLe (cellLe_trans hzy_le hyx)

theorem cellGt_of_cellGt_of_cellLe {x y z : Cell}
    (hzy : cellGt z y = true) (hxy : cellLe x y = true) :
    cellGt z x = true := by
  have hzx_some := compare?_isSome_trans
    (compare?_isSome_of_cellGt hzy)
    (compare?_isSome_symm (compare?_isSome_of_cellLe hxy))
  cases hgt : cellGt z x with
  | true => rfl
  | false =>
    have hzx_le := cellLe_of_compare?_isSome_of_not_cellGt hzx_some hgt
    have := cellGt_eq_false_of_cellLe (cellLe_trans hzx_le hxy)
    simp [hzy] at this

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
