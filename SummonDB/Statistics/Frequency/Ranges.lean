import Mathlib.Algebra.Order.Field.Rat
import SummonDB.Statistics.Frequency.Columns

namespace SummonDB.Statistics

/-!
### Numeric Extrema Laws and Unconditional Range Pruning
-/

private theorem foldl_ext_rel (op : ℚ → ℚ → ℚ) (rel : ℚ → ℚ → Prop)
    (hrefl : ∀ a, rel a a)
    (htrans : ∀ {a b c}, rel a b → rel b c → rel a c)
    (hleft : ∀ a b, rel (op a b) a)
    (hright : ∀ a b, rel (op a b) b)
    (xs : List ℚ) (acc : ℚ) :
    rel (xs.foldl op acc) acc ∧ ∀ q ∈ xs, rel (xs.foldl op acc) q := by
  induction xs generalizing acc with
  | nil => exact ⟨hrefl acc, by simp⟩
  | cons a rest ih =>
    rcases ih (op acc a) with ⟨h1, h2⟩
    refine ⟨htrans h1 (hleft _ _), ?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hmem
    · exact htrans h1 (hright _ _)
    · exact h2 q hmem

private theorem foldl_ext_mem (op : ℚ → ℚ → ℚ)
    (hchoice : ∀ a b, op a b = a ∨ op a b = b)
    (xs : List ℚ) (acc : ℚ) :
    xs.foldl op acc = acc ∨ xs.foldl op acc ∈ xs := by
  induction xs generalizing acc with
  | nil => left; rfl
  | cons a rest ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rcases ih (op acc a) with h | h
    · rcases hchoice acc a with h' | h'
      · left; rw [h, h']
      · right; left; rw [h, h']
    · right; right; exact h

private theorem opt_foldl_rel {op : ℚ → ℚ → ℚ} {rel : ℚ → ℚ → Prop}
    (hrefl : ∀ a, rel a a)
    (htrans : ∀ {a b c}, rel a b → rel b c → rel a c)
    (hleft : ∀ a b, rel (op a b) a)
    (hright : ∀ a b, rel (op a b) b)
    {a : ℚ} {rest : List ℚ} {e : ℚ} (h : rest.foldl op a = e) :
    ∀ q ∈ a :: rest, rel e q := by
  subst h
  rcases foldl_ext_rel op rel hrefl htrans hleft hright rest a with ⟨h1, h2⟩
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hmem
  · exact h1
  · exact h2 q hmem

private theorem opt_foldl_mem {op : ℚ → ℚ → ℚ}
    (hchoice : ∀ a b, op a b = a ∨ op a b = b)
    {a : ℚ} {rest : List ℚ} {e : ℚ} (h : rest.foldl op a = e) :
    e ∈ a :: rest := by
  subst h
  rcases foldl_ext_mem op hchoice rest a with h1 | h2
  · rw [h1]; exact List.mem_cons_self ..
  · exact List.mem_cons_of_mem _ h2

theorem rat_min?_le {xs : List ℚ} {lo : ℚ} (h : xs.min? = some lo) :
    ∀ q ∈ xs, lo ≤ q := by
  cases xs <;> simp only [List.min?, reduceCtorEq, Option.some.injEq] at h
  exact opt_foldl_rel (op := min) (rel := (· ≤ ·)) le_refl (fun h1 h2 => le_trans h1 h2)
    min_le_left min_le_right h

theorem rat_min?_mem {xs : List ℚ} {lo : ℚ} (h : xs.min? = some lo) :
    lo ∈ xs := by
  cases xs <;> simp only [List.min?, reduceCtorEq, Option.some.injEq] at h
  exact opt_foldl_mem (op := min) (fun a b => (le_total a b).imp min_eq_left min_eq_right) h

theorem rat_max?_ge {xs : List ℚ} {hi : ℚ} (h : xs.max? = some hi) :
    ∀ q ∈ xs, q ≤ hi := by
  cases xs <;> simp only [List.max?, reduceCtorEq, Option.some.injEq] at h
  exact opt_foldl_rel (op := max) (rel := fun a b => b ≤ a) (fun _ => le_rfl)
    (fun h1 h2 => le_trans h2 h1) le_max_left le_max_right h

theorem rat_max?_mem {xs : List ℚ} {hi : ℚ} (h : xs.max? = some hi) :
    hi ∈ xs := by
  cases xs <;> simp only [List.max?, reduceCtorEq, Option.some.injEq] at h
  exact opt_foldl_mem (op := max)
    (fun a b => (le_total a b).imp max_eq_right max_eq_left |>.symm) h

theorem lowerNum_le {t : Table} {col : Nat} {lo : ℚ}
    (h : lowerNum? t col = some lo) : ∀ q ∈ numericValues t col, lo ≤ q :=
  rat_min?_le h

theorem upperNum_ge {t : Table} {col : Nat} {hi : ℚ}
    (h : upperNum? t col = some hi) : ∀ q ∈ numericValues t col, q ≤ hi :=
  rat_max?_ge h

theorem lowerNum_le_upperNum {t : Table} {col : Nat} {lo hi : ℚ}
    (hlo : lowerNum? t col = some lo) (hhi : upperNum? t col = some hi) : lo ≤ hi :=
  lowerNum_le hlo hi (rat_max?_mem hhi)

private theorem test_num_cmp_row (r : Row) (col : Nat) (c : ℚ) (isLt : Bool) :
    test (if isLt then .gt (.lit (.num c)) (.col col)
          else .gt (.col col) (.lit (.num c))) r =
      match (Row.atCol r col).number? with
      | some q => decide (if isLt then q < c else c < q)
      | none => false := by
  cases isLt <;> cases hcell : Row.atCol r col with
  | scalar a =>
    cases a with
    | num q =>
      simp only [Bool.false_eq_true, ↓reduceIte, test, Pred.eval, Expr.eval, hcell,
        Cell.sqlGt, Cell.num, Cell.compare?, Cell.number?, Truth.accept]
      rcases lt_trichotomy q c with hlt | rfl | hgt
      · simp [hlt, not_lt.mpr (le_of_lt hlt), ne_of_lt hlt, ne_of_gt hlt]
      · simp
      · simp [hgt, not_lt.mpr (le_of_lt hgt), ne_of_gt hgt, ne_of_lt hgt]
    | _ =>
      simp [test, Pred.eval, Expr.eval, hcell, Cell.sqlGt, Cell.num, Cell.compare?,
        Cell.number?, Truth.accept]
  | _ =>
    simp [test, Pred.eval, Expr.eval, hcell, Cell.sqlGt, Cell.num, Cell.compare?,
      Cell.number?, Truth.accept]

theorem filter_num_eq_numericValues (t : Table) (col : Nat) (pred : Pred) (cmp : ℚ → Bool)
    (hrow : ∀ r : Row, test pred r =
      match (Row.atCol r col).number? with
      | some q => cmp q
      | none => false) :
    (t.filter (test pred)).length = ((numericValues t col).filter cmp).length := by
  unfold numericValues numbers
  induction t with
  | nil => simp
  | cons r rs ih =>
    rw [List.filter_cons, List.filterMap_cons, hrow]
    have heval : Expr.eval r (.col col) = Row.atCol r col := rfl
    rw [heval]
    cases (Row.atCol r col).number? with
    | none => simpa using ih
    | some q =>
      rw [List.filter_cons]
      cases hcmp : cmp q <;> simp [hcmp, ih]

theorem filter_gt_num_eq_numericValues (t : Table) (col : Nat) (c : ℚ) :
    (t.filter (test (.gt (.col col) (.lit (.num c))))).length =
      ((numericValues t col).filter fun q => decide (c < q)).length :=
  filter_num_eq_numericValues t col _ _ fun r => test_num_cmp_row r col c false

theorem filter_lt_num_eq_numericValues (t : Table) (col : Nat) (c : ℚ) :
    (t.filter (test (.gt (.lit (.num c)) (.col col)))).length =
      ((numericValues t col).filter fun q => decide (q < c)).length :=
  filter_num_eq_numericValues t col _ _ fun r => test_num_cmp_row r col c true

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
