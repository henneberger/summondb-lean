import Mathlib.Algebra.Order.Field.Rat
import SummonDB.Semantics.Predicates
import SummonDB.Semantics.Evaluation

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
    simp only [h, h1, h2, ↓reduceIte, Ordering.swap]
  · simp only [lt_irrefl, ↓reduceIte, Ordering.swap]
  · have h1 : ¬ a < b := not_lt_of_gt h
    have h2 : a ≠ b := ne_of_gt h
    simp only [h, h1, h2, ↓reduceIte, Ordering.swap]

private theorem ratCompare_isLE_iff (a b : ℚ) :
    (if a < b then Ordering.lt else if a = b then .eq else .gt).isLE = true ↔ a ≤ b := by
  rcases lt_trichotomy a b with h | rfl | h
  · simp only [h, ↓reduceIte, Ordering.isLE]
    exact Iff.intro (fun _ => le_of_lt h) (fun _ => trivial)
  · simp only [lt_irrefl, ↓reduceIte, Ordering.isLE, le_refl, iff_true]
  · have h1 : ¬ a < b := not_lt_of_gt h
    have h2 : a ≠ b := ne_of_gt h
    have h3 : ¬ a ≤ b := not_le_of_gt h
    simp only [h1, h2, ↓reduceIte, Ordering.isLE]
    exact Iff.intro (fun hf => by cases hf) (fun hle => absurd hle h3)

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
    rw [hswap] at hba
    cases hba
  | eq =>
    exact Std.LawfulEqOrd.eq_of_compare h
  | gt =>
    rw [h] at hab
    cases hab

private inductive ComparablePair : Cell → Cell → Ordering → Prop
  | num (a b : ℚ) : ComparablePair (.scalar (.num a)) (.scalar (.num b)) (if a < b then .lt else if a = b then .eq else .gt)
  | bool (a b : Bool) : ComparablePair (.scalar (.bool a)) (.scalar (.bool b)) (compare a b)
  | text (a b : String) : ComparablePair (.scalar (.text a)) (.scalar (.text b)) (compare a b)
  | binary (a b : List UInt8) : ComparablePair (.scalar (.binary a)) (.scalar (.binary b)) (compare a b)
  | date (a b : Int) : ComparablePair (.scalar (.date a)) (.scalar (.date b)) (compare a b)
  | timestamp (a b : Int) : ComparablePair (.scalar (.timestamp a)) (.scalar (.timestamp b)) (compare a b)
  | interval (a b : Int) : ComparablePair (.scalar (.interval a)) (.scalar (.interval b)) (compare a b)

private theorem comparablePair_of_compare? {x y : Cell} {o : Ordering}
    (h : x.compare? y = some o) : ComparablePair x y o := by
  cases x with
  | scalar ax =>
    cases y with
    | scalar ay =>
      cases ax with
      | num a => cases ay with | num b => cases h; exact .num a b | _ => cases h
      | bool a => cases ay with | bool b => cases h; exact .bool a b | _ => cases h
      | text a => cases ay with | text b => cases h; exact .text a b | _ => cases h
      | binary a => cases ay with | binary b => cases h; exact .binary a b | _ => cases h
      | date a => cases ay with | date b => cases h; exact .date a b | _ => cases h
      | timestamp a => cases ay with | timestamp b => cases h; exact .timestamp a b | _ => cases h
      | interval a => cases ay with | interval b => cases h; exact .interval a b | _ => cases h
      | null => cases ay <;> cases h
    | array _ | record _ | map _ => cases ax <;> cases h
  | array _ | record _ | map _ => cases y <;> cases h

private theorem cellLe_extract {x y : Cell} (h : cellLe x y = true) :
    ∃ o, ComparablePair x y o ∧ o.isLE = true := by
  unfold cellLe at h
  cases hc : x.compare? y with
  | none => rw [hc] at h; cases h
  | some o =>
    rw [hc] at h
    exact ⟨o, comparablePair_of_compare? hc, h⟩

theorem cell_compare?_swap (x y : Cell) :
    y.compare? x = (x.compare? y).map Ordering.swap := by
  cases hx : x.compare? y with
  | some o =>
    cases comparablePair_of_compare? hx with
    | num a b => exact congrArg some (ratCompare_swap a b)
    | bool a b => exact congrArg some (ord_swap_eq a b)
    | text a b => exact congrArg some (ord_swap_eq a b)
    | binary a b => exact congrArg some (ord_swap_eq a b)
    | date a b => exact congrArg some (ord_swap_eq a b)
    | timestamp a b => exact congrArg some (ord_swap_eq a b)
    | interval a b => exact congrArg some (ord_swap_eq a b)
  | none =>
    cases hy : y.compare? x with
    | none => rfl
    | some o =>
      have : x.compare? y = some o.swap := by
        cases comparablePair_of_compare? hy with
        | num a b => exact congrArg some (ratCompare_swap a b)
        | bool a b => exact congrArg some (ord_swap_eq a b)
        | text a b => exact congrArg some (ord_swap_eq a b)
        | binary a b => exact congrArg some (ord_swap_eq a b)
        | date a b => exact congrArg some (ord_swap_eq a b)
        | timestamp a b => exact congrArg some (ord_swap_eq a b)
        | interval a b => exact congrArg some (ord_swap_eq a b)
      rw [hx] at this; cases this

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
  rintro rfl
  rw [cellLe_null_left] at h
  cases h

theorem ne_null_of_cellLe_right {x y : Cell} (h : cellLe x y = true) : y ≠ .null := by
  rintro rfl
  rw [cellLe_null_right] at h
  cases h

private theorem ratCompare_self_isLE (a : ℚ) :
    (if a < a then Ordering.lt else if a = a then .eq else .gt).isLE = true := by
  rw [if_neg (lt_irrefl a), if_pos rfl]; rfl

theorem cellLe_refl_of_compare? {x y : Cell} {o : Ordering} (h : x.compare? y = some o) :
    cellLe x x = true := by
  cases comparablePair_of_compare? h with
  | num a _ => exact ratCompare_self_isLE a
  | bool a _ => change (compare a a).isLE = true; rw [Std.ReflOrd.compare_self]; rfl
  | text a _ => change (compare a a).isLE = true; rw [Std.ReflOrd.compare_self]; rfl
  | binary a _ => change (compare a a).isLE = true; rw [Std.ReflOrd.compare_self]; rfl
  | date a _ => change (compare a a).isLE = true; rw [Std.ReflOrd.compare_self]; rfl
  | timestamp a _ => change (compare a a).isLE = true; rw [Std.ReflOrd.compare_self]; rfl
  | interval a _ => change (compare a a).isLE = true; rw [Std.ReflOrd.compare_self]; rfl

theorem cellLe_trans {x y z : Cell} (hxy : cellLe x y = true) (hyz : cellLe y z = true) :
    cellLe x z = true := by
  rcases cellLe_extract hxy with ⟨_, pxy, hle1⟩
  rcases cellLe_extract hyz with ⟨_, pyz, hle2⟩
  cases pxy with
  | num a b =>
    cases pyz with
    | num _ c =>
      exact (ratCompare_isLE_iff a c).2
        (_root_.le_trans ((ratCompare_isLE_iff a b).1 hle1) ((ratCompare_isLE_iff b c).1 hle2))
  | bool a b => cases pyz with | bool _ c => exact Std.TransOrd.isLE_trans hle1 hle2
  | text a b => cases pyz with | text _ c => exact Std.TransOrd.isLE_trans hle1 hle2
  | binary a b => cases pyz with | binary _ c => exact Std.TransOrd.isLE_trans hle1 hle2
  | date a b => cases pyz with | date _ c => exact Std.TransOrd.isLE_trans hle1 hle2
  | timestamp a b => cases pyz with | timestamp _ c => exact Std.TransOrd.isLE_trans hle1 hle2
  | interval a b => cases pyz with | interval _ c => exact Std.TransOrd.isLE_trans hle1 hle2

theorem cellLe_antisymm {x y : Cell} (hxy : cellLe x y = true) (hyx : cellLe y x = true) :
    x = y := by
  rcases cellLe_extract hxy with ⟨_, pxy, hle1⟩
  rcases cellLe_extract hyx with ⟨_, pyx, hle2⟩
  cases pxy with
  | num a b =>
    cases pyx with
    | num _ _ =>
      congr 2
      exact _root_.le_antisymm ((ratCompare_isLE_iff a b).1 hle1) ((ratCompare_isLE_iff b a).1 hle2)
  | bool a b => cases pyx with | bool _ _ => congr 2; exact ord_antisymm hle1 hle2
  | text a b => cases pyx with | text _ _ => congr 2; exact ord_antisymm hle1 hle2
  | binary a b => cases pyx with | binary _ _ => congr 2; exact ord_antisymm hle1 hle2
  | date a b => cases pyx with | date _ _ => congr 2; exact ord_antisymm hle1 hle2
  | timestamp a b => cases pyx with | timestamp _ _ => congr 2; exact ord_antisymm hle1 hle2
  | interval a b => cases pyx with | interval _ _ => congr 2; exact ord_antisymm hle1 hle2

private theorem compare?_isSome_symm {x y : Cell} (h : (x.compare? y).isSome = true) :
    (y.compare? x).isSome = true := by
  rw [cell_compare?_swap]
  cases hx : x.compare? y with
  | none => rw [hx] at h; cases h
  | some _ => rfl

private theorem compare?_isSome_trans {x y z : Cell}
    (hxy : (x.compare? y).isSome = true) (hyz : (y.compare? z).isSome = true) :
    (x.compare? z).isSome = true := by
  cases hx : x.compare? y with
  | none => rw [hx] at hxy; cases hxy
  | some o1 =>
    cases hy : y.compare? z with
    | none => rw [hy] at hyz; cases hyz
    | some o2 =>
      cases comparablePair_of_compare? hx with
      | num _ _ => cases comparablePair_of_compare? hy with | num _ _ => rfl
      | bool _ _ => cases comparablePair_of_compare? hy with | bool _ _ => rfl
      | text _ _ => cases comparablePair_of_compare? hy with | text _ _ => rfl
      | binary _ _ => cases comparablePair_of_compare? hy with | binary _ _ => rfl
      | date _ _ => cases comparablePair_of_compare? hy with | date _ _ => rfl
      | timestamp _ _ => cases comparablePair_of_compare? hy with | timestamp _ _ => rfl
      | interval _ _ => cases comparablePair_of_compare? hy with | interval _ _ => rfl

private theorem compare?_isSome_of_cellLe {x y : Cell} (h : cellLe x y = true) :
    (x.compare? y).isSome = true := by
  unfold cellLe at h
  cases hc : x.compare? y with
  | none => rw [hc] at h; cases h
  | some _ => rfl

private theorem compare?_isSome_of_cellGt {x y : Cell} (h : cellGt x y = true) :
    (x.compare? y).isSome = true := by
  unfold cellGt at h
  cases hc : x.compare? y with
  | none => rw [hc] at h; cases h
  | some _ => rfl

private theorem cellLe_of_compare?_isSome_of_not_cellGt {x y : Cell}
    (h : (x.compare? y).isSome = true) (hng : cellGt x y = false) :
    cellLe x y = true := by
  unfold cellLe cellGt at *
  cases hc : x.compare? y with
  | none => rw [hc] at h; cases h
  | some o =>
    rw [hc] at hng
    cases o with
    | lt => rfl
    | eq => rfl
    | gt => cases hng

private theorem cellGt_eq_false_of_cellLe {x y : Cell} (h : cellLe x y = true) :
    cellGt x y = false := by
  unfold cellLe cellGt at *
  cases hc : x.compare? y with
  | none => rw [hc] at h; cases h
  | some o =>
    rw [hc] at h
    cases o with
    | lt => rfl
    | eq => rfl
    | gt => cases h

theorem not_cellGt_of_cellLe_of_not_cellGt {x y z : Cell}
    (hxy : cellLe x y = true) (hyz : cellGt y z = false) :
    cellGt x z = false := by
  cases hc : y.compare? z with
  | none =>
    cases hxz : x.compare? z with
    | none => unfold cellGt; rw [hxz]; rfl
    | some _ =>
      have hxz' : (x.compare? z).isSome = true := by rw [hxz]; rfl
      have hyz' := compare?_isSome_trans (compare?_isSome_symm (compare?_isSome_of_cellLe hxy)) hxz'
      rw [hc] at hyz'; cases hyz'
  | some _ =>
    have hyz_le := cellLe_of_compare?_isSome_of_not_cellGt (by rw [hc]; rfl) hyz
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
    rw [hyz] at this; cases this

theorem not_cellGt_of_not_cellGt_of_cellLe {x y z : Cell}
    (hzy : cellGt z y = false) (hyx : cellLe y x = true) :
    cellGt z x = false := by
  cases hc : z.compare? y with
  | none =>
    cases hzx : z.compare? x with
    | none => unfold cellGt; rw [hzx]; rfl
    | some _ =>
      have hzx' : (z.compare? x).isSome = true := by rw [hzx]; rfl
      have hzy' := compare?_isSome_trans hzx' (compare?_isSome_symm (compare?_isSome_of_cellLe hyx))
      rw [hc] at hzy'; cases hzy'
  | some _ =>
    have hzy_le := cellLe_of_compare?_isSome_of_not_cellGt (by rw [hc]; rfl) hzy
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
    rw [hzy] at this; cases this

theorem cellLe_of_compare?_gt {x y : Cell} (h : x.compare? y = some .gt) :
    cellLe y x = true := by
  have hswap := cell_compare?_swap x y
  rw [h] at hswap
  unfold cellLe; rw [hswap]; rfl

theorem cellLe_of_compare?_lt {x y : Cell} (h : x.compare? y = some .lt) :
    cellLe x y = true := by
  unfold cellLe; rw [h]; rfl

theorem cellLe_of_compare?_eq {x y : Cell} (h : x.compare? y = some .eq) :
    cellLe x y = true := by
  unfold cellLe; rw [h]; rfl

theorem cellLe_symm_of_compare?_eq {x y : Cell} (h : x.compare? y = some .eq) :
    cellLe y x = true := by
  have hswap := cell_compare?_swap x y
  rw [h] at hswap
  unfold cellLe; rw [hswap]; rfl

/-! ## Bridge between `cellGt` and `SummonDB.Pred.eval` / `test` -/

theorem accept_eq_true_iff (t : Truth) :
    Truth.accept t = true ↔ t = some true := by
  rcases t with _ | (_ | _) <;>
    first | exact Iff.intro (fun _ => rfl) (fun _ => rfl)
          | exact Iff.intro (fun h => by cases h) (fun h => by cases h)

theorem accept_or (p q : Truth) :
    Truth.accept (Truth.or p q) = (Truth.accept p || Truth.accept q) := by
  rcases p with _ | (_ | _) <;> rcases q with _ | (_ | _) <;> rfl

theorem test_or (a b : Pred) (r : Row) :
    test (.or a b) r = (test a r || test b r) := by
  exact accept_or (a.eval r) (b.eval r)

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
  unfold test Pred.eval
  rw [hev]; rfl

theorem test_neg_of_eval_false {p : Pred} {r : Row} (h : p.eval r = some false) :
    test (.neg p) r = true := by
  unfold test Pred.eval
  rw [h]; rfl

theorem eval_gt_eq_some_false_of_cellLe {r : Row} {a b : Expr}
    (h : cellLe (a.eval r) (b.eval r) = true) :
    (Pred.gt a b).eval r = some false := by
  unfold cellLe at h
  unfold Pred.eval Cell.sqlGt
  cases hc : (a.eval r).compare? (b.eval r) with
  | none => rw [hc] at h; cases h
  | some o =>
    rw [hc] at h
    cases o with
    | lt => rfl
    | eq => rfl
    | gt => cases h

theorem eval_eq_eq_some_false_of_ne {r : Row} {a b : Expr}
    (ha : a.eval r ≠ .null) (hb : b.eval r ≠ .null) (hne : a.eval r ≠ b.eval r) :
    (Pred.eq a b).eval r = some false := by
  unfold Pred.eval Cell.sqlEq
  simp [ha, hb, hne]

theorem ne_of_cellGt {x y : Cell} (h : cellGt x y = true) : x ≠ y := by
  intro heq
  subst heq
  have hle : cellLe x x = true := by
    unfold cellGt at h
    cases hc : x.compare? x with
    | none => rw [hc] at h; cases h
    | some o => exact cellLe_refl_of_compare? hc
  have hng := cellGt_eq_false_of_cellLe hle
  rw [h] at hng; cases hng

theorem ne_of_not_cellComparable {x y : Cell} (h : cellComparable x y = false)
    (hx : cellLe x x = true) : x ≠ y := by
  intro heq
  subst heq
  unfold cellComparable at h
  have hs := compare?_isSome_of_cellLe hx
  rw [hs] at h; cases h

theorem cellComparable_of_cellLe {x y : Cell} (h : cellLe x y = true) :
    cellComparable x y = true :=
  compare?_isSome_of_cellLe h

theorem cellComparable_symm {x y : Cell} (h : cellComparable x y = true) :
    cellComparable y x = true :=
  compare?_isSome_symm h

theorem cellComparable_trans {x y z : Cell}
    (hxy : cellComparable x y = true) (hyz : cellComparable y z = true) :
    cellComparable x z = true :=
  compare?_isSome_trans hxy hyz

theorem test_notDistinct_iff (r : Row) (a b : Expr) :
    test (.notDistinct a b) r = true ↔ a.eval r = b.eval r := by
  simp [test, Pred.eval, Truth.accept]

theorem eval_notDistinct_eq_some_false_iff (r : Row) (a b : Expr) :
    (Pred.notDistinct a b).eval r = some false ↔ a.eval r ≠ b.eval r := by
  simp [Pred.eval]

end SummonDB.Storage
