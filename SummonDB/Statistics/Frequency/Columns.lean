import SummonDB.Statistics.Frequency.Counts

namespace SummonDB.Statistics

/-!
## Exact Column Distribution Collection against SummonDB `Table` Semantics
-/

def columnCells (t : Table) (col : Nat) : List Cell :=
  t.map fun r => Row.atCol r col

def nonNullCells (t : Table) (col : Nat) : List Cell :=
  (columnCells t col).filter (· != .null)

def nullCount (t : Table) (col : Nat) : Nat :=
  (columnCells t col).count .null

def nonNullCount (t : Table) (col : Nat) : Nat :=
  (nonNullCells t col).length

def collectFreqs (t : Table) (col : Nat) : List (Cell × Nat) :=
  buildFreqTable (nonNullCells t col)

def nonNullNDV (t : Table) (col : Nat) : Nat :=
  (collectFreqs t col).length

def numericValues (t : Table) (col : Nat) : List ℚ :=
  numbers (.col col) t

def lowerNum? (t : Table) (col : Nat) : Option ℚ :=
  (numericValues t col).min?

def upperNum? (t : Table) (col : Nat) : Option ℚ :=
  (numericValues t col).max?

theorem nonNullCount_eq_present (t : Table) (col : Nat) :
    nonNullCount t col = (present (.col col) t).length := by
  unfold nonNullCount nonNullCells columnCells present
  rw [List.filter_map, List.length_map]
  rfl

theorem nullCount_add_nonNullCount (t : Table) (col : Nat) :
    nullCount t col + nonNullCount t col = t.length := by
  unfold nullCount nonNullCount nonNullCells columnCells
  induction t with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons, List.filter_cons, List.length_cons]
    by_cases h : Row.atCol r col = .null
    · simp [h, List.count_cons_self]
      omega
    · have hne : (Row.atCol r col != .null) = true := by simp [h]
      have hbeq : (Row.atCol r col == .null) = false := by simp [h]
      rw [List.count_cons, hbeq, hne]
      simp only [List.length_cons, beq_iff_eq, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      omega

theorem nullCount_le_length (t : Table) (col : Nat) : nullCount t col ≤ t.length := by
  have := nullCount_add_nonNullCount t col; omega

theorem nonNullCount_le_length (t : Table) (col : Nat) : nonNullCount t col ≤ t.length := by
  have := nullCount_add_nonNullCount t col; omega

theorem nonNullCells_all_ne_null (t : Table) (col : Nat) :
    ∀ c ∈ nonNullCells t col, c ≠ .null := by
  intro c hc
  simp [nonNullCells] at hc
  exact hc.2

theorem collectFreqs_no_null (t : Table) (col : Nat) :
    ∀ p ∈ collectFreqs t col, p.1 ≠ .null := by
  intro p hp
  have hmem : p.1 ∈ (collectFreqs t col).map Prod.fst := List.mem_map.mpr ⟨p, hp, rfl⟩
  rw [collectFreqs, mem_keys_buildFreqTable] at hmem
  exact nonNullCells_all_ne_null t col p.1 hmem

theorem collectFreqs_nodup (t : Table) (col : Nat) :
    ((collectFreqs t col).map Prod.fst).Nodup :=
  buildFreqTable_nodup_keys (nonNullCells t col)

theorem collectFreqs_pos (t : Table) (col : Nat) :
    ∀ p ∈ collectFreqs t col, 0 < p.2 :=
  buildFreqTable_pos (nonNullCells t col)

theorem collectFreqs_sum (t : Table) (col : Nat) :
    freqSum (collectFreqs t col) = nonNullCount t col :=
  freqSum_buildFreqTable (nonNullCells t col)

theorem collectFreqs_sum_add_nullCount (t : Table) (col : Nat) :
    freqSum (collectFreqs t col) + nullCount t col = t.length := by
  rw [collectFreqs_sum, Nat.add_comm]
  exact nullCount_add_nonNullCount t col

theorem collectFreqs_lookup (t : Table) (col : Nat) (x : Cell) :
    freqLookup (collectFreqs t col) x =
      if x = .null then 0 else (columnCells t col).count x := by
  unfold collectFreqs
  rw [freqLookup_buildFreqTable]
  unfold nonNullCells
  induction (columnCells t col) with
  | nil => simp
  | cons a rest ih =>
    by_cases ha : a = .null
    · subst ha
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.filter_cons, ih]
      by_cases hx : x = .null
      · simp [hx]
      · simp [hx, List.count_cons, beq_iff_eq, Ne.symm hx]
    · have hne : (a != .null) = true := by simp [ha]
      simp only [List.filter_cons, hne, ↓reduceIte]
      by_cases hax : a = x
      · subst hax
        simp [ha, List.count_cons_self, ih]
      · by_cases hx : x = .null
        · subst hx
          simp [List.count_cons, beq_iff_eq, ha, ih]
        · simp [hx, List.count_cons, beq_iff_eq, hax, ih]

theorem nonNullNDV_eq_dedup (t : Table) (col : Nat) :
    nonNullNDV t col = (nonNullCells t col).dedup.length :=
  buildFreqTable_length_eq_dedup (nonNullCells t col)

theorem nonNullNDV_le_nonNullCount (t : Table) (col : Nat) :
    nonNullNDV t col ≤ nonNullCount t col := by
  unfold nonNullNDV
  rw [← collectFreqs_sum t col]
  exact length_le_freqSum_of_pos (collectFreqs_pos t col)

theorem nonNullNDV_le_length (t : Table) (col : Nat) :
    nonNullNDV t col ≤ t.length :=
  le_trans (nonNullNDV_le_nonNullCount t col) (nonNullCount_le_length t col)

theorem nonNullNDV_eq_zero_iff (t : Table) (col : Nat) :
    nonNullNDV t col = 0 ↔ nonNullCount t col = 0 := by
  constructor
  · intro h
    have hnil : collectFreqs t col = [] := List.eq_nil_of_length_eq_zero h
    rw [← collectFreqs_sum t col, hnil]
    rfl
  · intro h
    have := nonNullNDV_le_nonNullCount t col
    omega

theorem nonNullNDV_empty (col : Nat) : nonNullNDV [] col = 0 := rfl

theorem nonNullNDV_all_null (t : Table) (col : Nat)
    (h : ∀ r ∈ t, Row.atCol r col = .null) : nonNullNDV t col = 0 := by
  rw [nonNullNDV_eq_zero_iff]
  unfold nonNullCount nonNullCells columnCells
  have hempty : (t.map (fun r => Row.atCol r col)).filter (· != .null) = [] := by
    rw [List.filter_eq_nil_iff]
    intro c hc
    rcases List.mem_map.mp hc with ⟨r, hr, rfl⟩
    simp [h r hr]
  rw [hempty]
  rfl

/-!
### Exact Filter Cardinality Laws
-/

theorem filter_isNull_length (t : Table) (col : Nat) :
    (t.filter (test (.isNull (.col col)))).length = nullCount t col := by
  unfold nullCount columnCells
  induction t with
  | nil => simp
  | cons r rs ih =>
    simp only [List.filter_cons, List.map_cons, test, Pred.eval, Expr.eval, Truth.accept,
      Option.getD_some]
    by_cases h : Row.atCol r col = .null
    · simp [h, List.count_cons_self, ih]
    · simp [h, List.count_cons_of_ne (Ne.symm h), ih]

theorem filter_eq_length (t : Table) (col : Nat) (v : Cell) :
    (t.filter (test (.eq (.col col) (.lit v)))).length =
      freqLookup (collectFreqs t col) v := by
  rw [collectFreqs_lookup]
  unfold columnCells
  induction t with
  | nil => simp
  | cons r rs ih =>
    simp only [List.filter_cons, List.map_cons]
    have htest : test (.eq (.col col) (.lit v)) r = decide (Row.atCol r col ≠ .null ∧ Row.atCol r col = v) := by
      simp only [test, Pred.eval, Expr.eval, Cell.sqlEq]
      by_cases hr : Row.atCol r col = .null
      · simp [hr, Truth.accept]
      · by_cases hv : v = .null
        · simp [hr, hv, Truth.accept]
        · simp [hr, hv, Truth.accept]
    rw [htest]
    by_cases hv : v = .null
    · subst hv
      simp only [↓reduceIte] at ih ⊢
      have hfalse : decide (Row.atCol r col ≠ .null ∧ Row.atCol r col = .null) = false := by
        simp
      rw [hfalse]
      exact ih
    · simp only [hv, ↓reduceIte] at ih ⊢
      by_cases heq : Row.atCol r col = v
      · have hrne : Row.atCol r col ≠ .null := by rw [heq]; exact hv
        simp [heq, hrne, hv, List.count_cons_self, ih]
      · simp [heq, List.count_cons, beq_iff_eq, ih]

theorem filter_notDistinct_length (t : Table) (col : Nat) (v : Cell) :
    (t.filter (test (.notDistinct (.col col) (.lit v)))).length =
      if v = .null then nullCount t col else freqLookup (collectFreqs t col) v := by
  by_cases hv : v = .null
  · subst hv
    simp only [↓reduceIte, ← filter_isNull_length t col]
    have hfilt : t.filter (test (.notDistinct (.col col) (.lit .null))) =
        t.filter (test (.isNull (.col col))) := by
      apply List.filter_congr
      intro r _
      simp [test, Pred.eval, Expr.eval, Truth.accept]
    rw [hfilt]
  · simp only [hv, ↓reduceIte, ← filter_eq_length t col v]
    have hfilt : t.filter (test (.notDistinct (.col col) (.lit v))) =
        t.filter (test (.eq (.col col) (.lit v))) := by
      apply List.filter_congr
      intro r _
      simp only [test, Pred.eval, Expr.eval, Cell.sqlEq, Truth.accept]
      by_cases hr : Row.atCol r col = .null
      · simp [hr, Ne.symm hv]
      · simp [hr, hv]
    rw [hfilt]

end SummonDB.Statistics
