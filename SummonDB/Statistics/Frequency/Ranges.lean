import SummonDB.Statistics.Frequency.Columns

namespace SummonDB.Statistics

/-!
### Numeric Extrema Laws and Unconditional Range Pruning
-/

private theorem foldl_min_le (xs : List ℚ) (acc : ℚ) :
    xs.foldl min acc ≤ acc ∧ ∀ q ∈ xs, xs.foldl min acc ≤ q := by
  induction xs generalizing acc with
  | nil => simp
  | cons a rest ih =>
    rcases ih (min acc a) with ⟨h1, h2⟩
    refine ⟨le_trans h1 (min_le_left _ _), ?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hmem
    · exact le_trans h1 (min_le_right _ _)
    · exact h2 q hmem

private theorem foldl_max_ge (xs : List ℚ) (acc : ℚ) :
    acc ≤ xs.foldl max acc ∧ ∀ q ∈ xs, q ≤ xs.foldl max acc := by
  induction xs generalizing acc with
  | nil => simp
  | cons a rest ih =>
    rcases ih (max acc a) with ⟨h1, h2⟩
    refine ⟨le_trans (le_max_left _ _) h1, ?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hmem
    · exact le_trans (le_max_right _ _) h1
    · exact h2 q hmem

private theorem foldl_max_mem (xs : List ℚ) (acc : ℚ) :
    xs.foldl max acc = acc ∨ xs.foldl max acc ∈ xs := by
  induction xs generalizing acc with
  | nil => left; rfl
  | cons a rest ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rcases ih (max acc a) with h | h
    · rcases le_total acc a with hle | hle
      · right; left; rw [h, max_eq_right hle]
      · left; rw [h, max_eq_left hle]
    · right; right; exact h

private theorem foldl_min_mem (xs : List ℚ) (acc : ℚ) :
    xs.foldl min acc = acc ∨ xs.foldl min acc ∈ xs := by
  induction xs generalizing acc with
  | nil => left; rfl
  | cons a rest ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rcases ih (min acc a) with h | h
    · rcases le_total acc a with hle | hle
      · left; rw [h, min_eq_left hle]
      · right; left; rw [h, min_eq_right hle]
    · right; right; exact h

theorem rat_min?_le {xs : List ℚ} {lo : ℚ} (h : xs.min? = some lo) :
    ∀ q ∈ xs, lo ≤ q := by
  cases xs with
  | nil => simp [List.min?] at h
  | cons a rest =>
    simp only [List.min?, Option.some.injEq] at h
    subst h
    rcases foldl_min_le rest a with ⟨h1, h2⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hmem
    · exact h1
    · exact h2 q hmem

theorem rat_min?_mem {xs : List ℚ} {lo : ℚ} (h : xs.min? = some lo) :
    lo ∈ xs := by
  cases xs with
  | nil => simp [List.min?] at h
  | cons a rest =>
    simp only [List.min?, Option.some.injEq] at h
    subst h
    rcases foldl_min_mem rest a with h1 | h2
    · rw [h1]; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ h2

theorem rat_max?_ge {xs : List ℚ} {hi : ℚ} (h : xs.max? = some hi) :
    ∀ q ∈ xs, q ≤ hi := by
  cases xs with
  | nil => simp [List.max?] at h
  | cons a rest =>
    simp only [List.max?, Option.some.injEq] at h
    subst h
    rcases foldl_max_ge rest a with ⟨h1, h2⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hmem
    · exact h1
    · exact h2 q hmem

theorem rat_max?_mem {xs : List ℚ} {hi : ℚ} (h : xs.max? = some hi) :
    hi ∈ xs := by
  cases xs with
  | nil => simp [List.max?] at h
  | cons a rest =>
    simp only [List.max?, Option.some.injEq] at h
    subst h
    rcases foldl_max_mem rest a with h1 | h2
    · rw [h1]; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ h2

theorem lowerNum_le {t : Table} {col : Nat} {lo : ℚ}
    (h : lowerNum? t col = some lo) : ∀ q ∈ numericValues t col, lo ≤ q :=
  rat_min?_le h

theorem upperNum_ge {t : Table} {col : Nat} {hi : ℚ}
    (h : upperNum? t col = some hi) : ∀ q ∈ numericValues t col, q ≤ hi :=
  rat_max?_ge h

theorem lowerNum_le_upperNum {t : Table} {col : Nat} {lo hi : ℚ}
    (hlo : lowerNum? t col = some lo) (hhi : upperNum? t col = some hi) : lo ≤ hi :=
  lowerNum_le hlo hi (rat_max?_mem hhi)

private theorem test_gt_num_row (r : Row) (col : Nat) (c : ℚ) :
    test (.gt (.col col) (.lit (.num c))) r =
      match (Row.atCol r col).number? with
      | some q => decide (c < q)
      | none => false := by
  cases hcell : Row.atCol r col with
  | scalar a =>
    cases a with
    | num q =>
      simp only [test, Pred.eval, Expr.eval, hcell, Cell.sqlGt, Cell.num, Cell.compare?,
        Cell.number?, Truth.accept]
      by_cases h1 : q < c
      · have h2 : ¬ c < q := not_lt.mpr (le_of_lt h1)
        simp [h1, h2]
      · by_cases h2 : q = c
        · subst h2; simp
        · have h3 : c < q := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
          simp [h1, h2, h3]
    | _ =>
      simp [test, Pred.eval, Expr.eval, hcell, Cell.sqlGt, Cell.num, Cell.compare?,
        Cell.number?, Truth.accept]
  | _ =>
    simp [test, Pred.eval, Expr.eval, hcell, Cell.sqlGt, Cell.num, Cell.compare?,
      Cell.number?, Truth.accept]

private theorem test_lt_num_row (r : Row) (col : Nat) (c : ℚ) :
    test (.gt (.lit (.num c)) (.col col)) r =
      match (Row.atCol r col).number? with
      | some q => decide (q < c)
      | none => false := by
  cases hcell : Row.atCol r col with
  | scalar a =>
    cases a with
    | num q =>
      simp only [test, Pred.eval, Expr.eval, hcell, Cell.sqlGt, Cell.num, Cell.compare?,
        Cell.number?, Truth.accept]
      by_cases h1 : c < q
      · have h2 : ¬ q < c := not_lt.mpr (le_of_lt h1)
        simp [h1, h2]
      · by_cases h2 : c = q
        · subst h2; simp
        · have h3 : q < c := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
          simp [h1, h2, h3]
    | _ =>
      simp [test, Pred.eval, Expr.eval, hcell, Cell.sqlGt, Cell.num, Cell.compare?,
        Cell.number?, Truth.accept]
  | _ =>
    simp [test, Pred.eval, Expr.eval, hcell, Cell.sqlGt, Cell.num, Cell.compare?,
      Cell.number?, Truth.accept]

theorem filter_gt_num_eq_numericValues (t : Table) (col : Nat) (c : ℚ) :
    (t.filter (test (.gt (.col col) (.lit (.num c))))).length =
      ((numericValues t col).filter fun q => decide (c < q)).length := by
  unfold numericValues numbers
  induction t with
  | nil => simp
  | cons r rs ih =>
    rw [List.filter_cons, List.filterMap_cons, test_gt_num_row]
    have heval : Expr.eval r (.col col) = Row.atCol r col := rfl
    rw [heval]
    cases (Row.atCol r col).number? with
    | none => simpa using ih
    | some q =>
      rw [List.filter_cons]
      by_cases h : c < q <;> simp [h, ih]

theorem filter_lt_num_eq_numericValues (t : Table) (col : Nat) (c : ℚ) :
    (t.filter (test (.gt (.lit (.num c)) (.col col)))).length =
      ((numericValues t col).filter fun q => decide (q < c)).length := by
  unfold numericValues numbers
  induction t with
  | nil => simp
  | cons r rs ih =>
    rw [List.filter_cons, List.filterMap_cons, test_lt_num_row]
    have heval : Expr.eval r (.col col) = Row.atCol r col := rfl
    rw [heval]
    cases (Row.atCol r col).number? with
    | none => simpa using ih
    | some q =>
      rw [List.filter_cons]
      by_cases h : q < c <;> simp [h, ih]

theorem filter_gt_zero_of_upperNum {t : Table} {col : Nat} {hi c : ℚ}
    (hhi : upperNum? t col = some hi) (hc : hi ≤ c) :
    (t.filter (test (.gt (.col col) (.lit (.num c))))).length = 0 := by
  rw [filter_gt_num_eq_numericValues]
  have hempty : (numericValues t col).filter (fun q => decide (c < q)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro q hq
    have hqle : q ≤ hi := upperNum_ge hhi q hq
    simp [not_lt.mpr (le_trans hqle hc)]
  rw [hempty]
  rfl

theorem filter_lt_zero_of_lowerNum {t : Table} {col : Nat} {lo c : ℚ}
    (hlo : lowerNum? t col = some lo) (hc : c ≤ lo) :
    (t.filter (test (.gt (.lit (.num c)) (.col col)))).length = 0 := by
  rw [filter_lt_num_eq_numericValues]
  have hempty : (numericValues t col).filter (fun q => decide (q < c)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro q hq
    have hleq : lo ≤ q := lowerNum_le hlo q hq
    simp [not_lt.mpr (le_trans hc hleq)]
  rw [hempty]
  rfl

end SummonDB.Statistics
