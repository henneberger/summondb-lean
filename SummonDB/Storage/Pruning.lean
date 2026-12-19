import SummonDB.Semantics.Predicates
import SummonDB.Semantics.Evaluation
import Mathlib.Data.Rat.Lemmas

namespace SummonDB.Storage

/-!
# Certified Min/Max Segment Pruning and Exact Residual Filtering

This module implements certified zone-map (min/max + NULL) segment skipping
and exact residual filtering against the existing `SummonDB.Pred.eval` and
`SummonDB.test` semantics.

Key guarantees:
- Exact equivalence between pruned/residual execution and full-table filtering
  over concatenated segments, preserving row order, duplicate multiplicity,
  and SQL three-valued NULL semantics.
- Checked execution (`scanSegmentsChecked`) validates segment metadata before
  pruning and safely falls back to exact residual filtering on stale metadata.
-/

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

/-! ## Column zone maps and certified segment representation -/

/-- Min/max and NULL summary for one column inside a storage segment.
`bounds = none` certifies that the column contains no non-NULL values in the
segment (either the segment is empty or all entries in this column are NULL). -/
structure ColZoneMap where
  bounds : Option (Cell × Cell)
  hasNull : Bool
  rowCount : Nat := 0
  nullCount : Nat := 0
  deriving Repr, DecidableEq, Hashable

/-- Semantic validity invariant for a column zone map over `rows`:
- every NULL entry requires `hasNull = true`;
- every non-NULL entry lies within `[lo, hi]` under `cellLe` (which also
  certifies comparability and homogeneous scalar tag). -/
def ColZoneMap.Valid (col : Nat) (zm : ColZoneMap) (rows : Table) : Prop :=
  ∀ r ∈ rows,
    let v := Row.atCol r col
    if v = .null then
      zm.hasNull = true
    else
      ∃ b, zm.bounds = some b ∧ cellLe b.1 v = true ∧ cellLe v b.2 = true

/-- Computable per-row certificate check for `ColZoneMap`. -/
def ColZoneMap.checkRow (col : Nat) (zm : ColZoneMap) (r : Row) : Bool :=
  let v := Row.atCol r col
  if v == .null then
    zm.hasNull
  else
    match zm.bounds with
    | none => false
    | some (lo, hi) => cellLe lo v && cellLe v hi

/-- Computable certificate check verifying that `zm` is sound for `rows`. -/
def ColZoneMap.check (col : Nat) (zm : ColZoneMap) (rows : Table) : Bool :=
  rows.all (zm.checkRow col)

theorem ColZoneMap.checkRow_eq_true_iff (col : Nat) (zm : ColZoneMap) (r : Row) :
    zm.checkRow col r = true ↔
      (if Row.atCol r col = .null then
        zm.hasNull = true
      else
        ∃ b, zm.bounds = some b ∧ cellLe b.1 (Row.atCol r col) = true ∧
          cellLe (Row.atCol r col) b.2 = true) := by
  unfold checkRow
  by_cases hnull : Row.atCol r col = .null
  · simp [hnull]
  · simp only [beq_iff_eq, hnull, ↓reduceIte]
    cases hb : zm.bounds with
    | none => simp
    | some b =>
      rcases b with ⟨lo, hi⟩
      simp

theorem ColZoneMap.check_iff_valid (col : Nat) (zm : ColZoneMap) (rows : Table) :
    zm.check col rows = true ↔ zm.Valid col rows := by
  simp only [check, List.all_eq_true, Valid, checkRow_eq_true_iff]

/-- Incorporate one cell value into an accumulating zone map. Returns `none` if
a non-NULL cell is not comparable (e.g. composite type or mixed scalar types). -/
def ColZoneMap.addCell (zm : ColZoneMap) (v : Cell) : Option ColZoneMap :=
  if v == .null then
    some { zm with
      hasNull := true
      rowCount := zm.rowCount + 1
      nullCount := zm.nullCount + 1 }
  else
    match zm.bounds with
    | none =>
      if cellLe v v then
        some { zm with
          bounds := some (v, v)
          rowCount := zm.rowCount + 1 }
      else
        none
    | some (lo, hi) =>
      match v.compare? lo, v.compare? hi with
      | some oLo, some oHi =>
        let lo' := if oLo == .lt then v else lo
        let hi' := if oHi == .gt then v else hi
        some { zm with
          bounds := some (lo', hi')
          rowCount := zm.rowCount + 1 }
      | _, _ => none

/-- Build a certified `ColZoneMap` for column `col` over `rows`. Returns `none`
when the column contains incomparable or mixed-type non-NULL cells. -/
def ColZoneMap.ofRows (col : Nat) (rows : Table) : Option ColZoneMap :=
  rows.foldlM (fun zm r => zm.addCell (Row.atCol r col))
    { bounds := none, hasNull := false, rowCount := 0, nullCount := 0 }

private theorem ColZoneMap.addCell_valid {col : Nat} {zm zm' : ColZoneMap} {rows : Table} {r : Row}
    (hvalid : zm.Valid col rows)
    (hstep : zm.addCell (Row.atCol r col) = some zm') :
    zm'.Valid col (r :: rows) := by
  intro row hmem
  rcases List.mem_cons.1 hmem with rfl | hmem_tail
  · unfold addCell at hstep
    by_cases hnull : Row.atCol row col = .null
    · simp only [beq_iff_eq, hnull, ↓reduceIte, Option.some.injEq] at hstep
      subst hstep
      simp [hnull]
    · simp only [beq_iff_eq, hnull, ↓reduceIte] at hstep
      cases hb : zm.bounds with
      | none =>
        simp only [hb] at hstep
        cases hle : cellLe (Row.atCol row col) (Row.atCol row col) with
        | true =>
          simp only [hle, ↓reduceIte, Option.some.injEq] at hstep
          subst hstep
          simp [hnull, hle]
        | false =>
          simp [hle] at hstep
      | some b =>
        rcases b with ⟨lo, hi⟩
        simp only [hb] at hstep
        cases hLo : (Row.atCol row col).compare? lo with
        | none => simp [hLo] at hstep
        | some oLo =>
          cases hHi : (Row.atCol row col).compare? hi with
          | none => simp [hLo, hHi] at hstep
          | some oHi =>
            simp only [hLo, hHi, Option.some.injEq] at hstep
            subst hstep
            simp only [hnull, ↓reduceIte]
            refine ⟨(if oLo = .lt then Row.atCol row col else lo,
                     if oHi = .gt then Row.atCol row col else hi), rfl, ?_, ?_⟩
            · cases oLo with
              | lt => exact cellLe_refl_of_compare? hLo
              | eq => exact cellLe_symm_of_compare?_eq hLo
              | gt => exact cellLe_of_compare?_gt hLo
            · cases oHi with
              | lt => exact cellLe_of_compare?_lt hHi
              | eq => exact cellLe_of_compare?_eq hHi
              | gt => exact cellLe_refl_of_compare? hHi
  · have hold := hvalid row hmem_tail
    unfold addCell at hstep
    by_cases hnull : Row.atCol r col = .null
    · simp only [beq_iff_eq, hnull, ↓reduceIte, Option.some.injEq] at hstep
      subst hstep
      by_cases hrownull : Row.atCol row col = .null
      · simp [hrownull]
      · simp only [hrownull, ↓reduceIte] at hold ⊢
        exact hold
    · simp only [beq_iff_eq, hnull, ↓reduceIte] at hstep
      cases hb : zm.bounds with
      | none =>
        simp only [hb] at hstep
        cases hle : cellLe (Row.atCol r col) (Row.atCol r col) with
        | true =>
          simp only [hle, ↓reduceIte, Option.some.injEq] at hstep
          subst hstep
          by_cases hrownull : Row.atCol row col = .null
          · simp only [hrownull, ↓reduceIte] at hold ⊢
            exact hold
          · simp only [hrownull, ↓reduceIte, hb] at hold
            rcases hold with ⟨_, hcontra, _⟩
            cases hcontra
        | false =>
          simp [hle] at hstep
      | some b =>
        rcases b with ⟨lo, hi⟩
        simp only [hb] at hstep
        cases hLo : (Row.atCol r col).compare? lo with
        | none => simp [hLo] at hstep
        | some oLo =>
          cases hHi : (Row.atCol r col).compare? hi with
          | none => simp [hLo, hHi] at hstep
          | some oHi =>
            simp only [hLo, hHi, Option.some.injEq] at hstep
            subst hstep
            by_cases hrownull : Row.atCol row col = .null
            · simp only [hrownull, ↓reduceIte] at hold ⊢
              exact hold
            · simp only [hrownull, ↓reduceIte, hb] at hold ⊢
              rcases hold with ⟨b', hb', hlo_row, hrow_hi⟩
              injection hb' with hb_eq
              subst hb_eq
              refine ⟨(if oLo = .lt then Row.atCol r col else lo,
                       if oHi = .gt then Row.atCol r col else hi), rfl, ?_, ?_⟩
              · cases oLo with
                | lt => exact cellLe_trans (cellLe_of_compare?_lt hLo) hlo_row
                | eq => exact hlo_row
                | gt => exact hlo_row
              · cases oHi with
                | lt => exact hrow_hi
                | eq => exact hrow_hi
                | gt => exact cellLe_trans hrow_hi (cellLe_of_compare?_gt hHi)

private theorem ColZoneMap.foldlM_valid (col : Nat) (acc : ColZoneMap) (seen rows : Table)
    (hseen : acc.Valid col seen)
    (hfold : rows.foldlM (fun zm r => zm.addCell (Row.atCol r col)) acc = some res) :
    res.Valid col (rows ++ seen) := by
  induction rows generalizing acc seen with
  | nil =>
    simp only [List.foldlM_nil, pure, Option.some.injEq] at hfold
    subst hfold
    simpa using hseen
  | cons r rest ih =>
    simp only [List.foldlM_cons, bind, Option.bind] at hfold
    cases hstep : acc.addCell (Row.atCol r col) with
    | none => simp [hstep] at hfold
    | some acc' =>
      simp only [hstep] at hfold
      have hseen' : acc'.Valid col (r :: seen) := addCell_valid hseen hstep
      have hres := ih acc' (r :: seen) hseen' hfold
      intro row hmem
      apply hres row
      simp only [List.mem_append, List.mem_cons] at hmem ⊢
      rcases hmem with (rfl | hrest) | hseen_mem
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl hrest
      · exact Or.inr (Or.inr hseen_mem)

theorem ColZoneMap.ofRows_valid (col : Nat) (rows : Table) (zm : ColZoneMap)
    (h : ColZoneMap.ofRows col rows = some zm) :
    zm.Valid col rows := by
  have hempty : ({ bounds := none, hasNull := false, rowCount := 0, nullCount := 0 } : ColZoneMap).Valid col [] := by
    intro r hr; cases hr
  have hres := foldlM_valid col _ [] rows hempty h
  simpa using hres

/-- A columnar storage segment holding raw rows, per-column zone maps, and
optional encoded byte size for pruning telemetry. -/
structure Segment where
  rows : Table
  zones : List (Nat × ColZoneMap) := []
  byteSize : Nat := 0
  deriving Repr, DecidableEq, Hashable

/-- Look up the zone map for column `col` in `seg`. -/
def Segment.zone? (seg : Segment) (col : Nat) : Option ColZoneMap :=
  seg.zones.lookup col

/-- Validity invariant for a segment: every recorded zone map is sound for
`seg.rows`. -/
def Segment.Valid (seg : Segment) : Prop :=
  ∀ entry ∈ seg.zones, entry.2.Valid entry.1 seg.rows

/-- Computable certificate check verifying all zone maps in `seg`. -/
def Segment.check (seg : Segment) : Bool :=
  seg.zones.all (fun entry => entry.2.check entry.1 seg.rows)

theorem Segment.check_iff_valid (seg : Segment) :
    seg.check = true ↔ seg.Valid := by
  simp only [check, List.all_eq_true, Valid, ColZoneMap.check_iff_valid]

private theorem mem_of_lookup_eq_some {α β : Type} [BEq α] [LawfulBEq α]
    {xs : List (α × β)} {k : α} {v : β} (h : xs.lookup k = some v) : (k, v) ∈ xs := by
  induction xs with
  | nil => simp [List.lookup] at h
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    simp only [List.lookup] at h
    by_cases hk : k == k'
    · simp only [hk, ↓reduceIte, Option.some.injEq] at h
      have hkeq : k = k' := eq_of_beq hk
      subst hkeq; subst h
      exact List.mem_cons_self ..
    · simp only [hk, Bool.false_eq_true, ↓reduceIte] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem Segment.zone?_valid {seg : Segment} {col : Nat} {zm : ColZoneMap}
    (hvalid : seg.Valid) (hzone : seg.zone? col = some zm) :
    zm.Valid col seg.rows := by
  exact hvalid (col, zm) (mem_of_lookup_eq_some hzone)

/-- Construct a certified segment by computing zone maps for the requested
columns. Columns with mixed/incomparable types are safely omitted. -/
def Segment.ofRows (rows : Table) (cols : List Nat) (byteSize : Nat := 0) : Segment :=
  { rows := rows
    zones := cols.filterMap (fun c => (ColZoneMap.ofRows c rows).map (fun zm => (c, zm)))
    byteSize := byteSize }

theorem Segment.ofRows_valid (rows : Table) (cols : List Nat) (byteSize : Nat := 0) :
    (Segment.ofRows rows cols byteSize).Valid := by
  intro entry hmem
  simp only [Segment.ofRows, List.mem_filterMap] at hmem
  rcases hmem with ⟨c, _, hmap⟩
  cases hzm : ColZoneMap.ofRows c rows with
  | none => simp [hzm] at hmap
  | some zm =>
    rw [hzm] at hmap
    simp only [Option.map, Option.some.injEq] at hmap
    subst hmap
    exact ColZoneMap.ofRows_valid c rows zm hzm

/-- Logical table represented by a sequence of concatenated storage segments. -/
def concatSegments (segs : List Segment) : Table :=
  segs.flatMap Segment.rows

/-! ## Certified pruning decisions and exact residual filtering -/

/-- Per-segment execution decision produced by metadata pruning:
- `skip`: guaranteed that no row in the segment satisfies the predicate.
- `acceptAll`: guaranteed that every row in the segment satisfies the predicate.
- `residual pred`: must evaluate `pred` row-by-row on the segment; `pred` is
  semantically equivalent to the original predicate on every row of the segment. -/
inductive SegmentDecision where
  | skip
  | acceptAll
  | residual (pred : Pred)
  deriving Repr, DecidableEq, Hashable

/-- Soundness contract for a `SegmentDecision` with respect to `Pred.eval`
(via `SummonDB.test`). -/
def SegmentDecision.Sound (rows : Table) (p : Pred) : SegmentDecision → Prop
  | .skip => ∀ r ∈ rows, test p r = false
  | .acceptAll => ∀ r ∈ rows, test p r = true
  | .residual q => ∀ r ∈ rows, test q r = test p r

/-- Execute a `SegmentDecision` on a segment's rows using exact residual
filtering via `SummonDB.test` (`Truth.accept ∘ Pred.eval`). -/
def evalDecision (rows : Table) : SegmentDecision → Table
  | .skip => []
  | .acceptAll => rows
  | .residual q => rows.filter (test q)

theorem evalDecision_eq_filter {rows : Table} {p : Pred} {d : SegmentDecision}
    (h : d.Sound rows p) :
    evalDecision rows d = rows.filter (test p) := by
  cases d with
  | skip =>
    simp only [evalDecision]
    symm
    rw [List.filter_eq_nil_iff]
    intro r hr
    simp [h r hr]
  | acceptAll =>
    simp only [evalDecision]
    symm
    exact List.filter_eq_self.2 h
  | residual q =>
    simp only [evalDecision]
    exact List.filter_congr (fun r hr => h r hr)

/-- Certified min/max decision for `Pred.gt a b` on `seg`.
Handles column-vs-literal (`col > lit`, `lit > col`), literal-vs-literal,
and column-vs-column comparisons, safely falling back to `.residual (.gt a b)`
for arbitrary expressions or missing zone maps. -/
def decideGt (seg : Segment) (a b : Expr) : SegmentDecision :=
  match a, b with
  | .col c, .lit v =>
    match seg.zone? c with
    | none => .residual (.gt a b)
    | some zm =>
      match zm.bounds with
      | none => .skip
      | some (lo, hi) =>
        if !(cellGt hi v) then
          .skip
        else if !zm.hasNull && cellGt lo v then
          .acceptAll
        else
          .residual (.gt a b)
  | .lit v, .col c =>
    match seg.zone? c with
    | none => .residual (.gt a b)
    | some zm =>
      match zm.bounds with
      | none => .skip
      | some (lo, hi) =>
        if !(cellGt v lo) then
          .skip
        else if !zm.hasNull && cellGt v hi then
          .acceptAll
        else
          .residual (.gt a b)
  | .lit v1, .lit v2 =>
    if cellGt v1 v2 then .acceptAll else .skip
  | .col c1, .col c2 =>
    match seg.zone? c1, seg.zone? c2 with
    | some zm1, some zm2 =>
      match zm1.bounds, zm2.bounds with
      | none, _ | _, none => .skip
      | some (lo1, hi1), some (lo2, hi2) =>
        if !(cellGt hi1 lo2) then
          .skip
        else if !zm1.hasNull && !zm2.hasNull && cellGt lo1 hi2 then
          .acceptAll
        else
          .residual (.gt a b)
    | some zm1, none =>
      if zm1.bounds.isNone then .skip else .residual (.gt a b)
    | none, some zm2 =>
      if zm2.bounds.isNone then .skip else .residual (.gt a b)
    | none, none => .residual (.gt a b)
  | _, _ => .residual (.gt a b)

/-- Certified min/max decision for `Pred.eq a b` on `seg`. -/
def decideEq (seg : Segment) (a b : Expr) : SegmentDecision :=
  match a, b with
  | .col c, .lit v | .lit v, .col c =>
    if v == .null then
      .skip
    else
      match seg.zone? c with
      | none => .residual (.eq a b)
      | some zm =>
        match zm.bounds with
        | none => .skip
        | some (lo, hi) =>
          if !(cellLe lo v && cellLe v hi) then
            .skip
          else if !zm.hasNull && lo == v && hi == v then
            .acceptAll
          else
            .residual (.eq a b)
  | _, _ => .residual (.eq a b)

/-- Certified segment-level decision with exact residual simplification for
general `Pred`, built around `decideGt`, `decideEq`, NULL metadata, and
boolean connectives under SQL three-valued logic. -/
def decideSegment (seg : Segment) : Pred → SegmentDecision
  | .const true => .acceptAll
  | .const false => .skip
  | .unknown => .skip
  | .gt a b => decideGt seg a b
  | .eq a b => decideEq seg a b
  | .isNull (.col c) =>
    match seg.zone? c with
    | none => .residual (.isNull (.col c))
    | some zm =>
      if !zm.hasNull then
        .skip
      else if zm.bounds.isNone then
        .acceptAll
      else
        .residual (.isNull (.col c))
  | .and a b =>
    match decideSegment seg a, decideSegment seg b with
    | .skip, _ | _, .skip => .skip
    | .acceptAll, .acceptAll => .acceptAll
    | .acceptAll, .residual b' => .residual b'
    | .residual a', .acceptAll => .residual a'
    | .residual a', .residual b' => .residual (.and a' b')
  | .or a b =>
    match decideSegment seg a, decideSegment seg b with
    | .acceptAll, _ | _, .acceptAll => .acceptAll
    | .skip, .skip => .skip
    | .skip, .residual b' => .residual b'
    | .residual a', .skip => .residual a'
    | .residual a', .residual b' => .residual (.or a' b')
  | .neg p =>
    match decideSegment seg p with
    | .acceptAll => .skip
    | _ => .residual (.neg p)
  | p => .residual p

theorem decideGt_sound (seg : Segment) (hvalid : seg.Valid) (a b : Expr) :
    (decideGt seg a b).Sound seg.rows (.gt a b) := by
  cases a with
  | col c =>
    cases b with
    | lit v =>
      simp only [decideGt]
      cases hz : seg.zone? c with
      | none => simp only [hz]; intro r _; rfl
      | some zm =>
        have hzm := seg.zone?_valid hvalid hz
        cases hb : zm.bounds with
        | none =>
          simp only [hz, hb, SegmentDecision.Sound]
          intro r hr
          rw [test_gt]
          have hrow := hzm r hr
          by_cases hnull : Row.atCol r c = .null
          · simp [Expr.eval, hnull]
          · simp [hnull, hb] at hrow
        | some bnd =>
          rcases bnd with ⟨lo, hi⟩
          cases hgt : cellGt hi v with
          | false =>
            simp only [hz, hb, hgt, Bool.not_false, ↓reduceIte, SegmentDecision.Sound]
            intro r hr
            rw [test_gt]
            have hrow := hzm r hr
            by_cases hnull : Row.atCol r c = .null
            · simp [Expr.eval, hnull]
            · simp only [hnull, ↓reduceIte, hb] at hrow
              rcases hrow with ⟨b', hb', _, hle_hi⟩
              injection hb' with hbeq; subst hbeq
              exact not_cellGt_of_cellLe_of_not_cellGt hle_hi hgt
          | true =>
            simp only [hz, hb, hgt, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            by_cases hacc : (!zm.hasNull && cellGt lo v) = true
            · simp only [hacc, ↓reduceIte, SegmentDecision.Sound]
              intro r hr
              rw [test_gt]
              have hrow := hzm r hr
              have ⟨hnonull, hlo_gt⟩ : zm.hasNull = false ∧ cellGt lo v = true := by
                simpa [Bool.and_eq_true] using hacc
              by_cases hnull : Row.atCol r c = .null
              · simp [hnull, hnonull] at hrow
              · simp only [hnull, ↓reduceIte, hb] at hrow
                rcases hrow with ⟨b', hb', hlo_le, _⟩
                injection hb' with hbeq; subst hbeq
                exact cellGt_of_cellLe_of_cellGt hlo_le hlo_gt
            · simp only [hacc, ↓reduceIte]
              intro r _; rfl
    | col c2 =>
      simp only [decideGt]
      cases hz1 : seg.zone? c with
      | none =>
        cases hz2 : seg.zone? c2 with
        | none => simp only [hz1, hz2]; intro r _; rfl
        | some zm2 =>
          have hzm2 := seg.zone?_valid hvalid hz2
          cases hb2 : zm2.bounds with
          | none =>
            simp only [hz1, hz2, hb2, Option.isNone_none, ↓reduceIte, SegmentDecision.Sound]
            intro r hr
            rw [test_gt]
            have hrow2 := hzm2 r hr
            by_cases hnull2 : Row.atCol r c2 = .null
            · simp [Expr.eval, hnull2]
            · simp [hnull2, hb2] at hrow2
          | some _ =>
            simp only [hz1, hz2, hb2, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
            intro r _; rfl
      | some zm1 =>
        have hzm1 := seg.zone?_valid hvalid hz1
        cases hz2 : seg.zone? c2 with
        | none =>
          cases hb1 : zm1.bounds with
          | none =>
            simp only [hz1, hz2, hb1, Option.isNone_none, ↓reduceIte, SegmentDecision.Sound]
            intro r hr
            rw [test_gt]
            have hrow1 := hzm1 r hr
            by_cases hnull1 : Row.atCol r c = .null
            · simp [Expr.eval, hnull1]
            · simp [hnull1, hb1] at hrow1
          | some _ =>
            simp only [hz1, hz2, hb1, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
            intro r _; rfl
        | some zm2 =>
          have hzm2 := seg.zone?_valid hvalid hz2
          cases hb1 : zm1.bounds with
          | none =>
            simp only [hz1, hz2, hb1, SegmentDecision.Sound]
            intro r hr
            rw [test_gt]
            have hrow1 := hzm1 r hr
            by_cases hnull1 : Row.atCol r c = .null
            · simp [Expr.eval, hnull1]
            · simp [hnull1, hb1] at hrow1
          | some bnd1 =>
            rcases bnd1 with ⟨lo1, hi1⟩
            cases hb2 : zm2.bounds with
            | none =>
              simp only [hz1, hz2, hb1, hb2, SegmentDecision.Sound]
              intro r hr
              rw [test_gt]
              have hrow2 := hzm2 r hr
              by_cases hnull2 : Row.atCol r c2 = .null
              · simp [Expr.eval, hnull2]
              · simp [hnull2, hb2] at hrow2
            | some bnd2 =>
              rcases bnd2 with ⟨lo2, hi2⟩
              cases hgt : cellGt hi1 lo2 with
              | false =>
                simp only [hz1, hz2, hb1, hb2, hgt, Bool.not_false, ↓reduceIte, SegmentDecision.Sound]
                intro r hr
                rw [test_gt]
                have hrow1 := hzm1 r hr
                have hrow2 := hzm2 r hr
                by_cases hnull1 : Row.atCol r c = .null
                · simp [Expr.eval, hnull1]
                · by_cases hnull2 : Row.atCol r c2 = .null
                  · simp [Expr.eval, hnull2]
                  · simp only [hnull1, ↓reduceIte, hb1] at hrow1
                    simp only [hnull2, ↓reduceIte, hb2] at hrow2
                    rcases hrow1 with ⟨b1', hb1', _, hle1⟩
                    rcases hrow2 with ⟨b2', hb2', hle2, _⟩
                    injection hb1' with hb1eq; subst hb1eq
                    injection hb2' with hb2eq; subst hb2eq
                    have h1 := not_cellGt_of_cellLe_of_not_cellGt hle1 hgt
                    exact not_cellGt_of_not_cellGt_of_cellLe h1 hle2
              | true =>
                simp only [hz1, hz2, hb1, hb2, hgt, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                by_cases hacc : (!zm1.hasNull && !zm2.hasNull && cellGt lo1 hi2) = true
                · simp only [hacc, ↓reduceIte, SegmentDecision.Sound]
                  intro r hr
                  rw [test_gt]
                  have hrow1 := hzm1 r hr
                  have hrow2 := hzm2 r hr
                  have ⟨⟨hnn1, hnn2⟩, hgt12⟩ :
                      (zm1.hasNull = false ∧ zm2.hasNull = false) ∧ cellGt lo1 hi2 = true := by
                    simpa [Bool.and_eq_true] using hacc
                  by_cases hnull1 : Row.atCol r c = .null
                  · simp [hnull1, hnn1] at hrow1
                  · by_cases hnull2 : Row.atCol r c2 = .null
                    · simp [hnull2, hnn2] at hrow2
                    · simp only [hnull1, ↓reduceIte, hb1] at hrow1
                      simp only [hnull2, ↓reduceIte, hb2] at hrow2
                      rcases hrow1 with ⟨b1', hb1', hle1, _⟩
                      rcases hrow2 with ⟨b2', hb2', _, hle2⟩
                      injection hb1' with hb1eq; subst hb1eq
                      injection hb2' with hb2eq; subst hb2eq
                      have h1 := cellGt_of_cellLe_of_cellGt hle1 hgt12
                      exact cellGt_of_cellGt_of_cellLe h1 hle2
                · simp only [hacc, ↓reduceIte]
                  intro r _; rfl
    | abs _ | add _ _ | mul _ _ =>
      intro r _; rfl
  | lit v =>
    cases b with
    | col c =>
      simp only [decideGt]
      cases hz : seg.zone? c with
      | none => simp only [hz]; intro r _; rfl
      | some zm =>
        have hzm := seg.zone?_valid hvalid hz
        cases hb : zm.bounds with
        | none =>
          simp only [hz, hb, SegmentDecision.Sound]
          intro r hr
          rw [test_gt]
          have hrow := hzm r hr
          by_cases hnull : Row.atCol r c = .null
          · simp [Expr.eval, hnull]
          · simp [hnull, hb] at hrow
        | some bnd =>
          rcases bnd with ⟨lo, hi⟩
          cases hgt : cellGt v lo with
          | false =>
            simp only [hz, hb, hgt, Bool.not_false, ↓reduceIte, SegmentDecision.Sound]
            intro r hr
            rw [test_gt]
            have hrow := hzm r hr
            by_cases hnull : Row.atCol r c = .null
            · simp [Expr.eval, hnull]
            · simp only [hnull, ↓reduceIte, hb] at hrow
              rcases hrow with ⟨b', hb', hlo_le, _⟩
              injection hb' with hbeq; subst hbeq
              exact not_cellGt_of_not_cellGt_of_cellLe hgt hlo_le
          | true =>
            simp only [hz, hb, hgt, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            by_cases hacc : (!zm.hasNull && cellGt v hi) = true
            · simp only [hacc, ↓reduceIte, SegmentDecision.Sound]
              intro r hr
              rw [test_gt]
              have hrow := hzm r hr
              have ⟨hnonull, hv_gt⟩ : zm.hasNull = false ∧ cellGt v hi = true := by
                simpa [Bool.and_eq_true] using hacc
              by_cases hnull : Row.atCol r c = .null
              · simp [hnull, hnonull] at hrow
              · simp only [hnull, ↓reduceIte, hb] at hrow
                rcases hrow with ⟨b', hb', _, hle_hi⟩
                injection hb' with hbeq; subst hbeq
                exact cellGt_of_cellGt_of_cellLe hv_gt hle_hi
            · simp only [hacc, ↓reduceIte]
              intro r _; rfl
    | lit v2 =>
      simp only [decideGt]
      cases h : cellGt v v2 with
      | true =>
        simp only [h, ↓reduceIte, SegmentDecision.Sound]
        intro r _; rw [test_gt]; exact h
      | false =>
        simp only [h, Bool.false_eq_true, ↓reduceIte, SegmentDecision.Sound]
        intro r _; rw [test_gt]; exact h
    | abs _ | add _ _ | mul _ _ =>
      intro r _; rfl
  | abs _ | add _ _ | mul _ _ =>
    intro r _; rfl

private theorem test_eq_iff (r : Row) (a b : Expr) :
    test (.eq a b) r = true ↔ a.eval r ≠ .null ∧ a.eval r = b.eval r := by
  rw [← Pred.eq_spec, ← accept_eq_true_iff, test]

private theorem test_eq_false_of_not {r : Row} {a b : Expr}
    (h : ¬ (a.eval r ≠ .null ∧ a.eval r = b.eval r)) :
    test (.eq a b) r = false := by
  cases ht : test (.eq a b) r
  · rfl
  · exact False.elim (h ((test_eq_iff r a b).1 ht))

theorem decideEq_sound (seg : Segment) (hvalid : seg.Valid) (a b : Expr) :
    (decideEq seg a b).Sound seg.rows (.eq a b) := by
  cases a with
  | col c =>
    cases b with
    | lit v =>
      simp only [decideEq]
      by_cases hvnull : v = .null
      · simp only [beq_iff_eq, hvnull, ↓reduceIte, SegmentDecision.Sound]
        intro r _
        apply test_eq_false_of_not
        intro ⟨hnn, heq⟩
        exact hnn (by simpa [Expr.eval, hvnull] using heq)
      · simp only [beq_iff_eq, hvnull, ↓reduceIte]
        cases hz : seg.zone? c with
        | none => simp only [hz]; intro r _; rfl
        | some zm =>
          have hzm := seg.zone?_valid hvalid hz
          cases hb : zm.bounds with
          | none =>
            simp only [hz, hb, SegmentDecision.Sound]
            intro r hr
            apply test_eq_false_of_not
            intro ⟨hnn, _⟩
            have hrow := hzm r hr
            simp [Expr.eval] at hnn
            simp [hnn, hb] at hrow
          | some bnd =>
            rcases bnd with ⟨lo, hi⟩
            cases hin : (cellLe lo v && cellLe v hi) with
            | false =>
              simp only [hz, hb, hin, Bool.not_false, ↓reduceIte, SegmentDecision.Sound]
              intro r hr
              apply test_eq_false_of_not
              intro ⟨hnn, heq⟩
              have hrow := hzm r hr
              simp [Expr.eval] at hnn heq
              simp only [hnn, ↓reduceIte, hb] at hrow
              rcases hrow with ⟨b', hb', hlo, hhi⟩
              injection hb' with hbeq; subst hbeq
              rw [heq] at hlo hhi
              simp [hlo, hhi] at hin
            | true =>
              simp only [hz, hb, hin, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              by_cases hacc : (!zm.hasNull && lo == v && hi == v) = true
              · simp only [hacc, ↓reduceIte, SegmentDecision.Sound]
                intro r hr
                rw [test_eq_iff]
                have ⟨⟨hnn, hlo_eq⟩, hhi_eq⟩ :
                    (zm.hasNull = false ∧ lo = v) ∧ hi = v := by
                  simpa [Bool.and_eq_true] using hacc
                have hrow := hzm r hr
                by_cases hnull : Row.atCol r c = .null
                · simp [hnull, hnn] at hrow
                · simp only [hnull, ↓reduceIte, hb] at hrow
                  rcases hrow with ⟨b', hb', hlo, hhi⟩
                  injection hb' with hbeq; subst hbeq
                  subst hlo_eq; subst hhi_eq
                  exact ⟨hnull, (cellLe_antisymm hlo hhi).symm⟩
              · simp only [hacc, ↓reduceIte]
                intro r _; rfl
    | col _ | abs _ | add _ _ | mul _ _ => intro r _; rfl
  | lit v =>
    cases b with
    | col c =>
      simp only [decideEq]
      by_cases hvnull : v = .null
      · simp only [beq_iff_eq, hvnull, ↓reduceIte, SegmentDecision.Sound]
        intro r _
        apply test_eq_false_of_not
        intro ⟨hnn, _⟩
        exact hnn rfl
      · simp only [beq_iff_eq, hvnull, ↓reduceIte]
        cases hz : seg.zone? c with
        | none => simp only [hz]; intro r _; rfl
        | some zm =>
          have hzm := seg.zone?_valid hvalid hz
          cases hb : zm.bounds with
          | none =>
            simp only [hz, hb, SegmentDecision.Sound]
            intro r hr
            apply test_eq_false_of_not
            intro ⟨hnn, heq⟩
            have hrow := hzm r hr
            simp [Expr.eval] at hnn heq
            by_cases hnull : Row.atCol r c = .null
            · exact hnn (heq.trans hnull)
            · simp [hnull, hb] at hrow
          | some bnd =>
            rcases bnd with ⟨lo, hi⟩
            cases hin : (cellLe lo v && cellLe v hi) with
            | false =>
              simp only [hz, hb, hin, Bool.not_false, ↓reduceIte, SegmentDecision.Sound]
              intro r hr
              apply test_eq_false_of_not
              intro ⟨hnn, heq⟩
              have hrow := hzm r hr
              simp [Expr.eval] at hnn heq
              have hcnn : Row.atCol r c ≠ .null := by rw [← heq]; exact hnn
              simp only [hcnn, ↓reduceIte, hb] at hrow
              rcases hrow with ⟨b', hb', hlo, hhi⟩
              injection hb' with hbeq; subst hbeq
              rw [← heq] at hlo hhi
              simp [hlo, hhi] at hin
            | true =>
              simp only [hz, hb, hin, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              by_cases hacc : (!zm.hasNull && lo == v && hi == v) = true
              · simp only [hacc, ↓reduceIte, SegmentDecision.Sound]
                intro r hr
                rw [test_eq_iff]
                have ⟨⟨hnn, hlo_eq⟩, hhi_eq⟩ :
                    (zm.hasNull = false ∧ lo = v) ∧ hi = v := by
                  simpa [Bool.and_eq_true] using hacc
                have hrow := hzm r hr
                by_cases hnull : Row.atCol r c = .null
                · simp [hnull, hnn] at hrow
                · simp only [hnull, ↓reduceIte, hb] at hrow
                  rcases hrow with ⟨b', hb', hlo, hhi⟩
                  injection hb' with hbeq; subst hbeq
                  subst hlo_eq; subst hhi_eq
                  exact ⟨hvnull, cellLe_antisymm hlo hhi⟩
              · simp only [hacc, ↓reduceIte]
                intro r _; rfl
    | lit _ | abs _ | add _ _ | mul _ _ => intro r _; rfl
  | abs _ | add _ _ | mul _ _ => intro r _; rfl

theorem decideSegment_sound (seg : Segment) (hvalid : seg.Valid) (p : Pred) :
    (decideSegment seg p).Sound seg.rows p := by
  induction p with
  | const b =>
    cases b <;> intro r _ <;> rfl
  | unknown =>
    intro r _; rfl
  | isNull e =>
    cases e with
    | col c =>
      simp only [decideSegment]
      cases hz : seg.zone? c with
      | none => simp only [hz]; intro r _; rfl
      | some zm =>
        have hzm := seg.zone?_valid hvalid hz
        cases hnulls : zm.hasNull with
        | false =>
          simp only [hz, hnulls, Bool.not_false, ↓reduceIte, SegmentDecision.Sound]
          intro r hr
          have hrow := hzm r hr
          by_cases hnull : Row.atCol r c = .null
          · simp [hnull, hnulls] at hrow
          · simp [test, Pred.eval, Expr.eval, Truth.accept, hnull]
        | true =>
          simp only [hz, hnulls, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases hb : zm.bounds with
          | none =>
            simp only [hb, Option.isNone_none, ↓reduceIte, SegmentDecision.Sound]
            intro r hr
            have hrow := hzm r hr
            by_cases hnull : Row.atCol r c = .null
            · simp [test, Pred.eval, Expr.eval, Truth.accept, hnull]
            · simp [hnull, hb] at hrow
          | some _ =>
            simp only [hb, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
            intro r _; rfl
    | lit _ | abs _ | add _ _ | mul _ _ => intro r _; rfl
  | notDistinct _ _ => intro r _; rfl
  | gt a b => exact decideGt_sound seg hvalid a b
  | eq a b => exact decideEq_sound seg hvalid a b
  | and a b iha ihb =>
    unfold decideSegment
    cases ha : decideSegment seg a <;> cases hb : decideSegment seg b <;>
      rw [ha] at iha <;> rw [hb] at ihb
    · intro r hr; simp [iha r hr]
    · intro r hr; simp [iha r hr]
    · intro r hr; simp [iha r hr]
    · intro r hr; simp [ihb r hr]
    · intro r hr; simp [iha r hr, ihb r hr]
    · intro r hr; simp [iha r hr, ihb r hr]
    · intro r hr; simp [ihb r hr]
    · intro r hr; simp [iha r hr, ihb r hr]
    · intro r hr; simp [iha r hr, ihb r hr]
  | or a b iha ihb =>
    unfold decideSegment
    cases ha : decideSegment seg a <;> cases hb : decideSegment seg b <;>
      rw [ha] at iha <;> rw [hb] at ihb
    · intro r hr; rw [test_or]; simp [iha r hr, ihb r hr]
    · intro r hr; rw [test_or]; simp [ihb r hr]
    · intro r hr; rw [test_or]; simp [iha r hr, ihb r hr]
    · intro r hr; rw [test_or]; simp [iha r hr]
    · intro r hr; rw [test_or]; simp [iha r hr]
    · intro r hr; rw [test_or]; simp [iha r hr]
    · intro r hr; rw [test_or]; simp [iha r hr, ihb r hr]
    · intro r hr; rw [test_or]; simp [ihb r hr]
    · intro r hr; rw [test_or, test_or]; simp [iha r hr, ihb r hr]
  | neg p ih =>
    unfold decideSegment
    cases hp : decideSegment seg p with
    | acceptAll =>
      rw [hp] at ih
      intro r hr
      exact test_neg_of_test_true (ih r hr)
    | skip => intro r _; rfl
    | residual _ => intro r _; rfl

/-! ## Single-segment and concatenated-segment scan execution -/

/-- Scan one segment using certified min/max pruning and exact residual
filtering. -/
def scanSegment (p : Pred) (seg : Segment) : Table :=
  evalDecision seg.rows (decideSegment seg p)

/-- Scan a list of concatenated segments with per-segment pruning and exact
residual filtering. -/
def scanSegments (p : Pred) (segs : List Segment) : Table :=
  segs.flatMap (scanSegment p)

/-- Runtime-checked scan of one segment: validates zone maps before pruning and
falls back to exact full-segment filtering if metadata is stale. -/
def scanSegmentChecked (p : Pred) (seg : Segment) : Table :=
  if seg.check then
    scanSegment p seg
  else
    seg.rows.filter (test p)

/-- Runtime-checked scan of concatenated segments: safe even under stale or
untrusted segment metadata. -/
def scanSegmentsChecked (p : Pred) (segs : List Segment) : Table :=
  segs.flatMap (scanSegmentChecked p)

theorem scanSegment_eq_filter (p : Pred) (seg : Segment) (hvalid : seg.Valid) :
    scanSegment p seg = seg.rows.filter (test p) :=
  evalDecision_eq_filter (decideSegment_sound seg hvalid p)

theorem scanSegment_eq_filter_eval (p : Pred) (seg : Segment) (hvalid : seg.Valid) :
    scanSegment p seg = seg.rows.filter (fun r => Truth.accept (p.eval r)) :=
  scanSegment_eq_filter p seg hvalid

theorem scanSegments_eq_filter (p : Pred) (segs : List Segment)
    (hvalid : ∀ seg ∈ segs, seg.Valid) :
    scanSegments p segs = (concatSegments segs).filter (test p) := by
  induction segs with
  | nil => rfl
  | cons seg rest ih =>
    have hrest : scanSegments p rest = (concatSegments rest).filter (test p) :=
      ih (fun s hs => hvalid s (List.mem_cons_of_mem _ hs))
    unfold scanSegments concatSegments at hrest ⊢
    simp only [List.flatMap_cons, List.filter_append]
    rw [scanSegment_eq_filter p seg (hvalid seg (List.mem_cons_self ..)), hrest]

theorem scanSegments_eq_filter_eval (p : Pred) (segs : List Segment)
    (hvalid : ∀ seg ∈ segs, seg.Valid) :
    scanSegments p segs = (concatSegments segs).filter (fun r => Truth.accept (p.eval r)) :=
  scanSegments_eq_filter p segs hvalid

theorem scanSegmentChecked_eq_filter (p : Pred) (seg : Segment) :
    scanSegmentChecked p seg = seg.rows.filter (test p) := by
  unfold scanSegmentChecked
  split
  · rename_i hcheck
    exact scanSegment_eq_filter p seg ((Segment.check_iff_valid seg).1 hcheck)
  · rfl

theorem scanSegmentsChecked_eq_filter (p : Pred) (segs : List Segment) :
    scanSegmentsChecked p segs = (concatSegments segs).filter (test p) := by
  induction segs with
  | nil => rfl
  | cons seg rest ih =>
    unfold scanSegmentsChecked concatSegments at ih ⊢
    simp only [List.flatMap_cons, List.filter_append]
    rw [scanSegmentChecked_eq_filter p seg, ih]

/-- Direct bridge to `SummonDB.DAG.Node.exec` for a `filter` over concatenated
certified segments. -/
theorem exec_filter_concatSegments (db : DB) (get : Nat → Table) (p : Pred) (i : Nat)
    (segs : List Segment) (hget : get i = concatSegments segs)
    (hvalid : ∀ seg ∈ segs, seg.Valid) :
    (DAG.Node.filter p i).exec db get = scanSegments p segs := by
  simp [DAG.Node.exec, hget, scanSegments_eq_filter p segs hvalid]

/-! ## Explicit NULL, `gt`, and duplicate-preservation corollaries -/

theorem decideGt_col_lit_skip_of_allNull {seg : Segment} {c : Nat} {zm : ColZoneMap} {v : Cell}
    (hz : seg.zone? c = some zm) (hb : zm.bounds = none) :
    decideGt seg (.col c) (.lit v) = .skip := by
  simp [decideGt, hz, hb]

theorem decideGt_lit_col_skip_of_allNull {seg : Segment} {c : Nat} {zm : ColZoneMap} {v : Cell}
    (hz : seg.zone? c = some zm) (hb : zm.bounds = none) :
    decideGt seg (.lit v) (.col c) = .skip := by
  simp [decideGt, hz, hb]

theorem decideGt_col_lit_skip_of_null_lit {seg : Segment} {c : Nat} {zm : ColZoneMap}
    (hz : seg.zone? c = some zm) :
    decideGt seg (.col c) (.lit .null) = .skip := by
  unfold decideGt
  simp only [hz]
  cases zm.bounds with
  | none => rfl
  | some b => simp [cellGt_null_right]

theorem decideGt_lit_col_skip_of_null_lit {seg : Segment} {c : Nat} {zm : ColZoneMap}
    (hz : seg.zone? c = some zm) :
    decideGt seg (.lit .null) (.col c) = .skip := by
  unfold decideGt
  simp only [hz]
  cases zm.bounds with
  | none => rfl
  | some b => simp [cellGt_null_left]

theorem decideGt_col_lit_ne_acceptAll_of_hasNull {seg : Segment} {c : Nat} {zm : ColZoneMap} {v : Cell}
    (hz : seg.zone? c = some zm) (hnull : zm.hasNull = true) :
    decideGt seg (.col c) (.lit v) ≠ .acceptAll := by
  unfold decideGt
  simp only [hz]
  cases zm.bounds with
  | none => intro h; cases h
  | some b =>
    rcases b with ⟨lo, hi⟩
    cases h : cellGt hi v <;> simp [h, hnull]

theorem decideGt_lit_col_ne_acceptAll_of_hasNull {seg : Segment} {c : Nat} {zm : ColZoneMap} {v : Cell}
    (hz : seg.zone? c = some zm) (hnull : zm.hasNull = true) :
    decideGt seg (.lit v) (.col c) ≠ .acceptAll := by
  unfold decideGt
  simp only [hz]
  cases zm.bounds with
  | none => intro h; cases h
  | some b =>
    rcases b with ⟨lo, hi⟩
    cases h : cellGt v lo <;> simp [h, hnull]

private theorem ColZoneMap.foldlM_allNull (col : Nat) (acc : ColZoneMap) (rows : Table)
    (hb : acc.bounds = none)
    (hall : ∀ r ∈ rows, Row.atCol r col = .null) :
    ∃ zm, rows.foldlM (fun zm r => zm.addCell (Row.atCol r col)) acc = some zm ∧
      zm.bounds = none := by
  induction rows generalizing acc with
  | nil =>
    exact ⟨acc, rfl, hb⟩
  | cons r rest ih =>
    have hr : Row.atCol r col = .null := hall r (List.mem_cons_self ..)
    have hstep : acc.addCell (Row.atCol r col) =
        some { acc with hasNull := true, rowCount := acc.rowCount + 1, nullCount := acc.nullCount + 1 } := by
      simp [ColZoneMap.addCell, hr]
    simp only [List.foldlM_cons, bind, Option.bind, hstep]
    exact ih _ hb (fun row hmem => hall row (List.mem_cons_of_mem _ hmem))

theorem ColZoneMap.ofRows_allNull (col : Nat) (rows : Table)
    (hall : ∀ r ∈ rows, Row.atCol r col = .null) :
    ∃ zm, ColZoneMap.ofRows col rows = some zm ∧ zm.bounds = none :=
  foldlM_allNull col _ rows rfl hall

theorem scanSegment_allNull_gt_col_lit {seg : Segment} {c : Nat} {zm : ColZoneMap} {v : Cell}
    (hz : seg.zone? c = some zm) (hb : zm.bounds = none) :
    scanSegment (.gt (.col c) (.lit v)) seg = [] := by
  simp [scanSegment, decideSegment, decideGt_col_lit_skip_of_allNull hz hb, evalDecision]

theorem scanSegment_allNull_gt_lit_col {seg : Segment} {c : Nat} {zm : ColZoneMap} {v : Cell}
    (hz : seg.zone? c = some zm) (hb : zm.bounds = none) :
    scanSegment (.gt (.lit v) (.col c)) seg = [] := by
  simp [scanSegment, decideSegment, decideGt_lit_col_skip_of_allNull hz hb, evalDecision]

theorem concatSegments_append (s1 s2 : List Segment) :
    concatSegments (s1 ++ s2) = concatSegments s1 ++ concatSegments s2 := by
  simp [concatSegments, List.flatMap_append]

theorem scanSegments_append (p : Pred) (s1 s2 : List Segment) :
    scanSegments p (s1 ++ s2) = scanSegments p s1 ++ scanSegments p s2 := by
  simp [scanSegments, List.flatMap_append]

theorem scanSegments_ofRows (p : Pred) (tables : List Table) (cols : List Nat) :
    scanSegments p (tables.map (fun t => Segment.ofRows t cols)) =
      (tables.flatMap id).filter (test p) := by
  have hvalid : ∀ seg ∈ tables.map (fun t => Segment.ofRows t cols), seg.Valid := by
    intro seg hmem
    rcases List.mem_map.1 hmem with ⟨t, _, rfl⟩
    exact Segment.ofRows_valid t cols
  rw [scanSegments_eq_filter p _ hvalid]
  simp [concatSegments, List.flatMap_map, Segment.ofRows]

theorem skip_gt_eval_ne_some_true {seg : Segment} (hvalid : seg.Valid) {a b : Expr}
    (hskip : decideGt seg a b = .skip) :
    ∀ r ∈ seg.rows, (Pred.gt a b).eval r ≠ some true := by
  have hsound := decideGt_sound seg hvalid a b
  rw [hskip] at hsound
  intro r hr hev
  have ht : test (.gt a b) r = true := (accept_eq_true_iff _).2 hev
  have hf := hsound r hr
  simp [ht] at hf

theorem acceptAll_gt_eval_eq_some_true {seg : Segment} (hvalid : seg.Valid) {a b : Expr}
    (hacc : decideGt seg a b = .acceptAll) :
    ∀ r ∈ seg.rows, (Pred.gt a b).eval r = some true := by
  have hsound := decideGt_sound seg hvalid a b
  rw [hacc] at hsound
  intro r hr
  exact (accept_eq_true_iff _).1 (hsound r hr)

theorem scanSegments_count_eq (p : Pred) (segs : List Segment)
    (hvalid : ∀ seg ∈ segs, seg.Valid) (row : Row) :
    (scanSegments p segs).count row = ((concatSegments segs).filter (test p)).count row := by
  rw [scanSegments_eq_filter p segs hvalid]

/-! ## Pruning telemetry and operation counters -/

/-- Measured execution counters for segment pruning over a table. -/
structure PruningMetrics where
  segmentsTotal : Nat := 0
  segmentsSkipped : Nat := 0
  segmentsAcceptedAll : Nat := 0
  segmentsResidual : Nat := 0
  rowsTotal : Nat := 0
  rowsSkipped : Nat := 0
  rowsAcceptedAll : Nat := 0
  rowsResidualEvaluated : Nat := 0
  rowsOutput : Nat := 0
  bytesTotal : Nat := 0
  bytesSkipped : Nat := 0
  deriving Repr, DecidableEq, Hashable

def PruningMetrics.add (a b : PruningMetrics) : PruningMetrics :=
  { segmentsTotal := a.segmentsTotal + b.segmentsTotal
    segmentsSkipped := a.segmentsSkipped + b.segmentsSkipped
    segmentsAcceptedAll := a.segmentsAcceptedAll + b.segmentsAcceptedAll
    segmentsResidual := a.segmentsResidual + b.segmentsResidual
    rowsTotal := a.rowsTotal + b.rowsTotal
    rowsSkipped := a.rowsSkipped + b.rowsSkipped
    rowsAcceptedAll := a.rowsAcceptedAll + b.rowsAcceptedAll
    rowsResidualEvaluated := a.rowsResidualEvaluated + b.rowsResidualEvaluated
    rowsOutput := a.rowsOutput + b.rowsOutput
    bytesTotal := a.bytesTotal + b.bytesTotal
    bytesSkipped := a.bytesSkipped + b.bytesSkipped }

/-- Execute certified pruning on one segment while recording rows/bytes skipped
and residual rows evaluated. -/
def scanSegmentWithMetrics (p : Pred) (seg : Segment) : Table × PruningMetrics :=
  let d := decideSegment seg p
  let out := evalDecision seg.rows d
  let n := seg.rows.length
  let metrics : PruningMetrics := match d with
    | .skip =>
      { segmentsTotal := 1, segmentsSkipped := 1,
        rowsTotal := n, rowsSkipped := n, rowsOutput := 0,
        bytesTotal := seg.byteSize, bytesSkipped := seg.byteSize }
    | .acceptAll =>
      { segmentsTotal := 1, segmentsAcceptedAll := 1,
        rowsTotal := n, rowsAcceptedAll := n, rowsOutput := n,
        bytesTotal := seg.byteSize, bytesSkipped := 0 }
    | .residual _ =>
      { segmentsTotal := 1, segmentsResidual := 1,
        rowsTotal := n, rowsResidualEvaluated := n, rowsOutput := out.length,
        bytesTotal := seg.byteSize, bytesSkipped := 0 }
  (out, metrics)

/-- Execute certified pruning over concatenated segments and aggregate metrics. -/
def scanSegmentsWithMetrics (p : Pred) (segs : List Segment) : Table × PruningMetrics :=
  segs.foldr
    (fun seg acc =>
      let (out, m) := scanSegmentWithMetrics p seg
      (out ++ acc.1, m.add acc.2))
    ([], {})

theorem scanSegmentWithMetrics_fst (p : Pred) (seg : Segment) :
    (scanSegmentWithMetrics p seg).1 = scanSegment p seg := rfl

theorem scanSegmentsWithMetrics_fst (p : Pred) (segs : List Segment) :
    (scanSegmentsWithMetrics p segs).1 = scanSegments p segs := by
  induction segs with
  | nil => rfl
  | cons seg rest ih =>
    unfold scanSegmentsWithMetrics scanSegments at ih ⊢
    simp only [List.foldr_cons, List.flatMap_cons]
    rw [scanSegmentWithMetrics_fst, ih]

theorem scanSegmentsWithMetrics_eq_filter (p : Pred) (segs : List Segment)
    (hvalid : ∀ seg ∈ segs, seg.Valid) :
    (scanSegmentsWithMetrics p segs).1 = (concatSegments segs).filter (test p) := by
  rw [scanSegmentsWithMetrics_fst, scanSegments_eq_filter p segs hvalid]

theorem scanSegmentWithMetrics_rows_partition (p : Pred) (seg : Segment) :
    let m := (scanSegmentWithMetrics p seg).2
    m.rowsTotal = m.rowsSkipped + m.rowsAcceptedAll + m.rowsResidualEvaluated := by
  unfold scanSegmentWithMetrics
  cases decideSegment seg p <;> simp

theorem scanSegmentWithMetrics_bytes_le (p : Pred) (seg : Segment) :
    (scanSegmentWithMetrics p seg).2.bytesSkipped ≤ (scanSegmentWithMetrics p seg).2.bytesTotal := by
  unfold scanSegmentWithMetrics
  cases decideSegment seg p <;> simp

private theorem scanSegmentsWithMetrics_cons (p : Pred) (seg : Segment) (rest : List Segment) :
    scanSegmentsWithMetrics p (seg :: rest) =
      ((scanSegmentWithMetrics p seg).1 ++ (scanSegmentsWithMetrics p rest).1,
       (scanSegmentWithMetrics p seg).2.add (scanSegmentsWithMetrics p rest).2) := rfl

theorem scanSegmentsWithMetrics_rows_partition (p : Pred) (segs : List Segment) :
    let m := (scanSegmentsWithMetrics p segs).2
    m.rowsTotal = m.rowsSkipped + m.rowsAcceptedAll + m.rowsResidualEvaluated := by
  induction segs with
  | nil => rfl
  | cons seg rest ih =>
    rw [scanSegmentsWithMetrics_cons]
    simp only [PruningMetrics.add]
    have hseg := scanSegmentWithMetrics_rows_partition p seg
    dsimp only at ih hseg ⊢
    omega

theorem scanSegmentsWithMetrics_bytes_le (p : Pred) (segs : List Segment) :
    (scanSegmentsWithMetrics p segs).2.bytesSkipped ≤
      (scanSegmentsWithMetrics p segs).2.bytesTotal := by
  induction segs with
  | nil => exact Nat.le_refl 0
  | cons seg rest ih =>
    rw [scanSegmentsWithMetrics_cons]
    simp only [PruningMetrics.add]
    have hseg := scanSegmentWithMetrics_bytes_le p seg
    omega

theorem scanSegmentsWithMetrics_rowsTotal (p : Pred) (segs : List Segment) :
    (scanSegmentsWithMetrics p segs).2.rowsTotal = (concatSegments segs).length := by
  induction segs with
  | nil => rfl
  | cons seg rest ih =>
    rw [scanSegmentsWithMetrics_cons]
    simp only [PruningMetrics.add, concatSegments, List.flatMap_cons, List.length_append] at ih ⊢
    have hseg : (scanSegmentWithMetrics p seg).2.rowsTotal = seg.rows.length := by
      unfold scanSegmentWithMetrics; cases decideSegment seg p <;> rfl
    omega

theorem scanSegmentsWithMetrics_rowsOutput (p : Pred) (segs : List Segment) :
    (scanSegmentsWithMetrics p segs).2.rowsOutput = (scanSegments p segs).length := by
  induction segs with
  | nil => rfl
  | cons seg rest ih =>
    rw [scanSegmentsWithMetrics_cons]
    simp only [PruningMetrics.add, scanSegments, List.flatMap_cons, List.length_append] at ih ⊢
    have hseg : (scanSegmentWithMetrics p seg).2.rowsOutput = (scanSegment p seg).length := by
      unfold scanSegmentWithMetrics scanSegment
      cases decideSegment seg p <;> simp [evalDecision]
    omega

end SummonDB.Storage
