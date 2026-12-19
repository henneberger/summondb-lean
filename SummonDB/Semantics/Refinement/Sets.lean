import SummonDB.Semantics.NullLaws
import SummonDB.Semantics.Observation
import SummonDB.Semantics.Evaluation

namespace SummonDB

/-! ## 1. Filter compositional laws -/

namespace FilterLaws

@[simp] theorem filter_const_true (t : Table) :
    t.filter (test (.const true)) = t := by
  induction t with
  | nil => rfl
  | cons x xs ih => simp [test, Pred.eval, ih]

@[simp] theorem filter_const_false (t : Table) :
    t.filter (test (.const false)) = [] := by
  induction t with
  | nil => rfl
  | cons x xs ih => simp [test, Pred.eval, ih]

@[simp] theorem filter_unknown (t : Table) :
    t.filter (test .unknown) = [] := by
  induction t with
  | nil => rfl
  | cons x xs ih => simp [test, Pred.eval, ih]

@[simp] theorem filter_neg_unknown (t : Table) :
    t.filter (test (.neg .unknown)) = [] := by
  induction t with
  | nil => rfl
  | cons x xs ih => simp [test, Pred.eval, ih]

theorem filter_and (a b : Pred) (t : Table) :
    (t.filter (test a)).filter (test b) = t.filter (test (.and a b)) := by
  induction t with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons, test_and]
    cases ha : test a x <;> cases hb : test b x <;> simp [ih, ha, hb]

theorem filter_comm (a b : Pred) (t : Table) :
    (t.filter (test a)).filter (test b) = (t.filter (test b)).filter (test a) := by
  rw [filter_and, filter_and]
  congr 1
  funext r
  simp only [test, Pred.eval_and_comm]

theorem filter_idem (p : Pred) (t : Table) :
    (t.filter (test p)).filter (test p) = t.filter (test p) := by
  rw [filter_and]
  congr 1
  funext r
  simp [test, Pred.eval]

theorem filter_congr {p q : Pred} {t : Table} (h : ∀ r ∈ t, test p r = test q r) :
    t.filter (test p) = t.filter (test q) := by
  induction t with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons, h x (by simp)]
    rw [ih fun r hr => h r (by simp [hr])]

theorem filter_append (p : Pred) (t₁ t₂ : Table) :
    (t₁ ++ t₂).filter (test p) = t₁.filter (test p) ++ t₂.filter (test p) :=
  List.filter_append t₁ t₂

/-- Exact-sequence filter pushdown through projection via column substitution. -/
theorem filter_project (p : Pred) (es : List Expr) (t : Table) :
    (t.map (project es)).filter (test p) =
      (t.filter (test (p.mapExpr (Expr.substCols es)))).map (project es) := by
  induction t with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons, List.filter_cons, Pred.test_substCols]
    cases test p (project es r) <;> simp [ih]

private theorem filter_eraseDups_loop {α : Type} [BEq α] [LawfulBEq α]
    (p : α → Bool) (xs acc : List α) :
    (List.eraseDups.loop xs acc).filter p =
      List.eraseDups.loop (xs.filter p) (acc.filter p) := by
  induction xs generalizing acc with
  | nil =>
    simp [List.eraseDups.loop, List.filter_reverse]
  | cons a as ih =>
    rw [List.eraseDups.loop]
    simp only [List.filter_cons]
    by_cases hpa : p a = true
    · simp only [hpa, ↓reduceIte]
      rw [List.eraseDups.loop]
      have helem : (acc.filter p).elem a = acc.elem a := by
        apply Bool.eq_iff_iff.mpr
        simp [List.elem_iff, List.mem_filter, hpa]
      rw [helem]
      cases acc.elem a
      · simp only [ih (a :: acc), List.filter_cons, hpa, ↓reduceIte]
      · exact ih acc
    · have hpa' : p a = false := Bool.eq_false_iff.mpr hpa
      simp only [hpa', Bool.false_eq_true, ↓reduceIte]
      cases acc.elem a
      · simp only [ih (a :: acc), List.filter_cons, hpa', Bool.false_eq_true, ↓reduceIte]
      · exact ih acc

/-- Exact-sequence commutation of `filter` and `eraseDups`. -/
theorem filter_eraseDups (p : Row → Bool) (t : Table) :
    t.eraseDups.filter p = (t.filter p).eraseDups := by
  simpa [List.eraseDups] using filter_eraseDups_loop p t []

theorem filter_bag_congr (p : Pred) {t₁ t₂ : Table} (h : BagEq t₁ t₂) :
    BagEq (t₁.filter (test p)) (t₂.filter (test p)) :=
  BagEq.filter (test p) h

theorem filter_set_congr (p : Pred) {t₁ t₂ : Table} (h : SetEq t₁ t₂) :
    SetEq (t₁.filter (test p)) (t₂.filter (test p)) :=
  SetEq.filter (test p) h

end FilterLaws

/-! ## 2. Set-operation (`matchBag`, `setRows`) count and equivalence laws -/

private theorem count_erase_row (r : Table) (a x : Row) :
    (r.erase a).count x = if x = a then r.count x - 1 else r.count x := by
  induction r with
  | nil =>
    by_cases h : x = a <;> simp [h]
  | cons y ys ih =>
    simp only [List.erase_cons]
    by_cases hya : y = a
    · subst hya
      simp only [beq_self_eq_true, ↓reduceIte]
      by_cases hxy : x = y
      · subst hxy
        simp [List.count_cons]
      · simp [hxy, List.count_cons, beq_false_of_ne (Ne.symm hxy)]
    · have hbeq : (y == a) = false := beq_false_of_ne hya
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, List.count_cons, ih]
      by_cases hxy : x = y
      · subst hxy
        have hxa : x ≠ a := hya
        simp [hxa]
      · have hbeq2 : (y == x) = false := beq_false_of_ne (Ne.symm hxy)
        simp [hbeq2]

/-- Exact multiset multiplicity of `matchBag true` (bag intersection): `min (l.count x) (r.count x)`. -/
theorem count_matchBag_true (l r : Table) (x : Row) :
    (matchBag true l r).count x = min (l.count x) (r.count x) := by
  induction l generalizing r with
  | nil => simp [matchBag]
  | cons a as ih =>
    unfold matchBag
    by_cases hxa : x = a
    · subst hxa
      by_cases hmem : x ∈ r
      · have hcont : r.contains x = true := List.contains_iff_mem.mpr hmem
        have hpos : 0 < r.count x := List.count_pos_iff.mpr hmem
        simp only [hcont, beq_self_eq_true, ↓reduceIte, List.count_cons, ih, count_erase_row]
        omega
      · have hcont : r.contains x = false := by
          cases hc : r.contains x
          · rfl
          · exact absurd (List.contains_iff_mem.mp hc) hmem
        have hzero : r.count x = 0 := List.count_eq_zero.mpr hmem
        simp [hmem, hcont, List.count_cons, ih, count_erase_row, hzero]
    · have hbeq : (a == x) = false := beq_false_of_ne (Ne.symm hxa)
      have herase : (r.erase a).count x = r.count x := by
        rw [count_erase_row]; simp [hxa]
      cases hcont : r.contains a
      · simp [List.count_cons, hbeq, ih, herase]
      · simp [List.count_cons, hbeq, ih, herase]

/-- Exact multiset multiplicity of `matchBag false` (bag difference): `l.count x - r.count x`. -/
theorem count_matchBag_false (l r : Table) (x : Row) :
    (matchBag false l r).count x = l.count x - r.count x := by
  induction l generalizing r with
  | nil => simp [matchBag]
  | cons a as ih =>
    unfold matchBag
    by_cases hxa : x = a
    · subst hxa
      by_cases hmem : x ∈ r
      · have hcont : r.contains x = true := List.contains_iff_mem.mpr hmem
        have hpos : 0 < r.count x := List.count_pos_iff.mpr hmem
        simp only [hcont, beq_iff_eq, Bool.true_eq_false, ↓reduceIte, List.count_cons,
          beq_self_eq_true, ih, count_erase_row]
        omega
      · have hcont : r.contains x = false := by
          cases hc : r.contains x
          · rfl
          · exact absurd (List.contains_iff_mem.mp hc) hmem
        have hzero : r.count x = 0 := List.count_eq_zero.mpr hmem
        simp only [hcont, beq_self_eq_true, ↓reduceIte, List.count_cons, ih, count_erase_row,
          hzero]
        omega
    · have hbeq : (a == x) = false := beq_false_of_ne (Ne.symm hxa)
      have herase : (r.erase a).count x = r.count x := by
        rw [count_erase_row]; simp [hxa]
      cases hcont : r.contains a
      · simp [List.count_cons, hbeq, ih, herase]
      · simp [List.count_cons, hbeq, ih, herase]

theorem matchBag_bag_congr (keep : Bool) {l₁ l₂ r₁ r₂ : Table}
    (hl : BagEq l₁ l₂) (hr : BagEq r₁ r₂) :
    BagEq (matchBag keep l₁ r₁) (matchBag keep l₂ r₂) := by
  rw [BagEq.iff_count]
  intro x
  have hlc := BagEq.iff_count.mp hl x
  have hrc := BagEq.iff_count.mp hr x
  cases keep
  · rw [count_matchBag_false, count_matchBag_false, hlc, hrc]
  · rw [count_matchBag_true, count_matchBag_true, hlc, hrc]

theorem mem_matchBag_true (l r : Table) (x : Row) :
    x ∈ matchBag true l r ↔ x ∈ l ∧ x ∈ r := by
  rw [← List.count_pos_iff, count_matchBag_true, Nat.lt_min, List.count_pos_iff, List.count_pos_iff]

theorem intersect_set_congr {l₁ l₂ r₁ r₂ : Table}
    (hl : SetEq l₁ l₂) (hr : SetEq r₁ r₂) :
    SetEq (matchBag true l₁ r₁) (matchBag true l₂ r₂) := by
  intro x
  rw [mem_matchBag_true, mem_matchBag_true, hl x, hr x]

theorem count_nodup_eq_ite {t : Table} (hnd : t.Nodup) (x : Row) :
    t.count x = if x ∈ t then 1 else 0 := by
  induction t with
  | nil => simp
  | cons a as ih =>
    rcases List.nodup_cons.mp hnd with ⟨ha, has⟩
    by_cases hxa : x = a
    · subst hxa
      have hzero : as.count x = 0 := List.count_eq_zero.mpr ha
      simp [List.count_cons, hzero]
    · have hbeq : (a == x) = false := beq_false_of_ne (Ne.symm hxa)
      simp [List.count_cons, hbeq, ih has, hxa]

theorem intersect_distinct_set_to_bag {l₁ l₂ r₁ r₂ : Table}
    (hl : SetEq l₁ l₂) (hr : SetEq r₁ r₂) :
    BagEq (matchBag true (setRows false l₁) r₁) (matchBag true (setRows false l₂) r₂) := by
  rw [BagEq.iff_count]
  intro x
  rw [count_matchBag_true, count_matchBag_true]
  simp only [setRows, Bool.false_eq_true, ↓reduceIte]
  rw [count_nodup_eq_ite (SetEq.nodup_eraseDups l₁),
      count_nodup_eq_ite (SetEq.nodup_eraseDups l₂)]
  simp only [SetEq.mem_eraseDups, hl x]
  by_cases hxl : x ∈ l₂
  · simp only [hxl, ↓reduceIte]
    by_cases hxr : x ∈ r₂
    · have h1 : 0 < r₁.count x := List.count_pos_iff.mpr ((hr x).mpr hxr)
      have h2 : 0 < r₂.count x := List.count_pos_iff.mpr hxr
      omega
    · have h1 : r₁.count x = 0 := List.count_eq_zero.mpr (fun h => hxr ((hr x).mp h))
      have h2 : r₂.count x = 0 := List.count_eq_zero.mpr hxr
      omega
  · simp [hxl]

theorem minus_distinct_set_to_bag {l₁ l₂ r₁ r₂ : Table}
    (hl : SetEq l₁ l₂) (hr : SetEq r₁ r₂) :
    BagEq (matchBag false (setRows false l₁) r₁) (matchBag false (setRows false l₂) r₂) := by
  rw [BagEq.iff_count]
  intro x
  rw [count_matchBag_false, count_matchBag_false]
  simp only [setRows, Bool.false_eq_true, ↓reduceIte]
  rw [count_nodup_eq_ite (SetEq.nodup_eraseDups l₁),
      count_nodup_eq_ite (SetEq.nodup_eraseDups l₂)]
  simp only [SetEq.mem_eraseDups, hl x]
  by_cases hxl : x ∈ l₂
  · simp only [hxl, ↓reduceIte]
    by_cases hxr : x ∈ r₂
    · have h1 : 0 < r₁.count x := List.count_pos_iff.mpr ((hr x).mpr hxr)
      have h2 : 0 < r₂.count x := List.count_pos_iff.mpr hxr
      omega
    · have h1 : r₁.count x = 0 := List.count_eq_zero.mpr (fun h => hxr ((hr x).mp h))
      have h2 : r₂.count x = 0 := List.count_eq_zero.mpr hxr
      omega
  · simp [hxl]

theorem setRows_bag_congr (all : Bool) {t₁ t₂ : Table} (h : BagEq t₁ t₂) :
    BagEq (setRows all t₁) (setRows all t₂) := by
  cases all
  · exact h.eraseDups
  · exact h

theorem setRows_set_congr (all : Bool) {t₁ t₂ : Table} (h : SetEq t₁ t₂) :
    SetEq (setRows all t₁) (setRows all t₂) := by
  cases all
  · exact SetEq.eraseDups_congr h
  · exact h

theorem setRows_false_set_to_bag {t₁ t₂ : Table} (h : SetEq t₁ t₂) :
    BagEq (setRows false t₁) (setRows false t₂) :=
  SetEq.toBagEq_eraseDups h

end SummonDB
