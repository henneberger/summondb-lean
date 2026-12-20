import SummonDB.Statistics.Calibration

namespace SummonDB.Statistics

/-!
# Index Dives with Configurable Range-Budget Fallback (`cost.index-dives`)

Models ordered index key slices (`SortedKeyIndex`), proves exact equivalence between
sorted-index range dives (`recordsInRange` / seek-and-scan slices) and SQL table filtering,
and provides budget-gated multi-range estimation that falls back to histogram statistics
past a configurable range threshold (`maxDiveRanges`).
-/

inductive NumericRange where
  | gt (c : ℚ)
  | lt (c : ℚ)
  | eq (c : ℚ)
  | between (lo hi : ℚ)
  deriving Repr, DecidableEq

def NumericRange.matches : NumericRange → ℚ → Bool
  | .gt c, q => decide (c < q)
  | .lt c, q => decide (q < c)
  | .eq c, q => decide (q = c)
  | .between lo hi, q => decide (lo ≤ q ∧ q ≤ hi)

structure SortedKeyIndex where
  keys : List ℚ
  provenance : StatProvenance := {}
  deriving Repr, DecidableEq

def SortedKeyIndex.Represents (idx : SortedKeyIndex) (xs : List ℚ) : Prop :=
  idx.keys.Pairwise (· ≤ ·) ∧ idx.keys.Perm xs

def SortedKeyIndex.build (t : Table) (col : Nat) (epoch : Nat := 0) : SortedKeyIndex :=
  { keys := sortRat (numericValues t col)
    provenance := { method := .exact, epoch := epoch, stale := false } }

theorem SortedKeyIndex.build_represents (t : Table) (col epoch : Nat) :
    (SortedKeyIndex.build t col epoch).Represents (numericValues t col) := by
  unfold SortedKeyIndex.build SortedKeyIndex.Represents sortRat
  refine ⟨?_, List.mergeSort_perm _ _⟩
  have h := List.sorted_mergeSort (le := fun (a b : ℚ) => decide (a ≤ b))
    (by intro a b c h1 h2; simp at h1 h2 ⊢; exact le_trans h1 h2)
    (by intro a b; simp; exact le_total a b)
    (numericValues t col)
  exact h.imp (by intro a b hab; exact of_decide_eq_true hab)

/-- Exact count of index entries matching `r`. -/
def SortedKeyIndex.recordsInRange (idx : SortedKeyIndex) (r : NumericRange) : Nat :=
  (idx.keys.filter r.matches).length

/-- B-tree seek-and-scan slice for closed range `[lo, hi]`: skip keys `< lo`, then take keys `≤ hi`. -/
def SortedKeyIndex.sliceBetween (idx : SortedKeyIndex) (lo hi : ℚ) : List ℚ :=
  (idx.keys.dropWhile fun q => decide (q < lo)).takeWhile fun q => decide (q ≤ hi)

private theorem takeWhile_le_eq_filter_le {ks : List ℚ} (hp : ks.Pairwise (· ≤ ·)) (hi : ℚ) :
    ks.takeWhile (fun q => decide (q ≤ hi)) = ks.filter (fun q => decide (q ≤ hi)) := by
  induction ks with
  | nil => rfl
  | cons a rest ih =>
    have ⟨ha, hrest⟩ := List.pairwise_cons.mp hp
    simp only [List.takeWhile_cons, List.filter_cons]
    by_cases hle : a ≤ hi
    · simp only [decide_eq_true hle, ↓reduceIte, ih hrest]
    · have hgt : hi < a := not_le.mp hle
      simp only [decide_eq_false hle, Bool.false_eq_true, ↓reduceIte]
      symm
      rw [List.filter_eq_nil_iff]
      intro q hq
      have haq : a ≤ q := ha q hq
      simp [not_le.mpr (lt_of_lt_of_le hgt haq)]

private theorem dropWhile_lt_eq_filter_ge {ks : List ℚ} (hp : ks.Pairwise (· ≤ ·)) (lo : ℚ) :
    ks.dropWhile (fun q => decide (q < lo)) = ks.filter (fun q => decide (lo ≤ q)) := by
  induction ks with
  | nil => rfl
  | cons a rest ih =>
    have ⟨ha, hrest⟩ := List.pairwise_cons.mp hp
    simp only [List.dropWhile_cons, List.filter_cons]
    by_cases hlt : a < lo
    · have hnotge : ¬ lo ≤ a := not_le.mpr hlt
      simp only [decide_eq_true hlt, decide_eq_false hnotge, Bool.false_eq_true, ↓reduceIte]
      exact ih hrest
    · have hge : lo ≤ a := not_lt.mp hlt
      simp only [decide_eq_false hlt, decide_eq_true hge, Bool.false_eq_true, ↓reduceIte]
      congr 1
      symm
      rw [List.filter_eq_self]
      intro q hq
      simp [le_trans hge (ha q hq)]

/-- On a sorted index, B-tree seek-and-scan (`sliceBetween`) matches `recordsInRange (.between lo hi)`
exactly. -/
theorem SortedKeyIndex.sliceBetween_length_eq {idx : SortedKeyIndex}
    (hp : idx.keys.Pairwise (· ≤ ·)) (lo hi : ℚ) :
    (idx.sliceBetween lo hi).length = idx.recordsInRange (.between lo hi) := by
  unfold SortedKeyIndex.sliceBetween SortedKeyIndex.recordsInRange
  rw [dropWhile_lt_eq_filter_ge hp lo]
  have hp_filt : (idx.keys.filter fun q => decide (lo ≤ q)).Pairwise (· ≤ ·) :=
    hp.filter _
  rw [takeWhile_le_eq_filter_le hp_filt hi]
  rw [List.filter_filter]
  congr 1
  apply List.filter_congr
  intro q _
  simp [NumericRange.matches, Bool.and_comm]

theorem SortedKeyIndex.recordsInRange_gt_eq_filter {idx : SortedKeyIndex} {t : Table} {col : Nat}
    (hr : idx.Represents (numericValues t col)) (c : ℚ) :
    idx.recordsInRange (.gt c) =
      (t.filter (test (.gt (.col col) (.lit (.num c))))).length := by
  rw [filter_gt_num_eq_numericValues]
  unfold SortedKeyIndex.recordsInRange NumericRange.matches
  exact (hr.2.filter _).length_eq

theorem SortedKeyIndex.recordsInRange_lt_eq_filter {idx : SortedKeyIndex} {t : Table} {col : Nat}
    (hr : idx.Represents (numericValues t col)) (c : ℚ) :
    idx.recordsInRange (.lt c) =
      (t.filter (test (.gt (.lit (.num c)) (.col col)))).length := by
  rw [filter_lt_num_eq_numericValues]
  unfold SortedKeyIndex.recordsInRange NumericRange.matches
  exact (hr.2.filter _).length_eq

theorem SortedKeyIndex.recordsInRange_eq_eq_filter {idx : SortedKeyIndex} {t : Table} {col : Nat}
    (hr : idx.Represents (numericValues t col)) (c : ℚ) :
    idx.recordsInRange (.eq c) =
      (t.filter (test (.eq (.col col) (.lit (.num c))))).length := by
  unfold SortedKeyIndex.recordsInRange NumericRange.matches
  have hperm : (idx.keys.filter fun q => decide (q = c)).length =
      ((numericValues t col).filter fun q => decide (q = c)).length :=
    (hr.2.filter _).length_eq
  rw [hperm]
  symm
  apply filter_num_eq_numericValues
  intro r
  cases hcell : Row.atCol r col with
  | scalar a =>
    cases a with
    | num q =>
      simp [test, Pred.eval, Expr.eval, hcell, Cell.sqlEq, Cell.num, Cell.null, Cell.number?,
        Truth.accept]
    | _ =>
      simp [test, Pred.eval, Expr.eval, hcell, Cell.sqlEq, Cell.num, Cell.null, Cell.number?,
        Truth.accept]
  | _ =>
    simp [test, Pred.eval, Expr.eval, hcell, Cell.sqlEq, Cell.num, Cell.null, Cell.number?,
      Truth.accept]

/-- Exact equivalence between closed-range index dive (`recordsInRange (.between lo hi)`) and
SQL table filtering for `NOT (lo > col) AND NOT (col > hi)` (which rejects NULLs and non-numbers). -/
theorem SortedKeyIndex.recordsInRange_between_eq_filter {idx : SortedKeyIndex} {t : Table} {col : Nat}
    (hr : idx.Represents (numericValues t col)) (lo hi : ℚ) :
    idx.recordsInRange (.between lo hi) =
      (t.filter (test (.and (.neg (.gt (.lit (.num lo)) (.col col)))
                             (.neg (.gt (.col col) (.lit (.num hi))))))).length := by
  unfold SortedKeyIndex.recordsInRange NumericRange.matches
  have hperm : (idx.keys.filter fun q => decide (lo ≤ q ∧ q ≤ hi)).length =
      ((numericValues t col).filter fun q => decide (lo ≤ q ∧ q ≤ hi)).length :=
    (hr.2.filter _).length_eq
  rw [hperm]
  symm
  apply filter_num_eq_numericValues
  intro r
  simp only [test_and]
  cases hcell : Row.atCol r col with
  | scalar a =>
    cases a with
    | num q =>
      simp only [test, Pred.eval, Expr.eval, hcell, Cell.sqlGt, Cell.num, Cell.compare?,
        Cell.number?, Truth.neg, Truth.accept]
      rcases lt_trichotomy lo q with h1 | h1 | h1 <;>
      rcases lt_trichotomy q hi with h2 | h2 | h2 <;>
      simp_all [le_of_lt, not_lt.mpr, ne_of_lt, ne_of_gt, not_le.mpr]
    | _ =>
      simp [test, Pred.eval, Expr.eval, hcell, Cell.sqlGt, Cell.num, Cell.compare?,
        Cell.number?, Truth.neg, Truth.accept]
  | _ =>
    simp [test, Pred.eval, Expr.eval, hcell, Cell.sqlGt, Cell.num, Cell.compare?,
      Cell.number?, Truth.neg, Truth.accept]

/-- B-tree seek-and-scan (`sliceBetween`) returns the exact SQL closed-range filter count. -/
theorem SortedKeyIndex.sliceBetween_eq_filter {idx : SortedKeyIndex} {t : Table} {col : Nat}
    (hr : idx.Represents (numericValues t col)) (lo hi : ℚ) :
    (idx.sliceBetween lo hi).length =
      (t.filter (test (.and (.neg (.gt (.lit (.num lo)) (.col col)))
                             (.neg (.gt (.col col) (.lit (.num hi))))))).length := by
  rw [sliceBetween_length_eq hr.1 lo hi, recordsInRange_between_eq_filter hr lo hi]

/-!
## Budget-Gated Multi-Range Index Dive with Histogram Fallback
-/

def estimateRangeFromDist (d : ColumnDistribution) : NumericRange → CardInterval
  | .gt c => d.filterGtInterval c
  | .lt c => d.filterLtInterval c
  | .eq c => d.filterEqInterval (.num c)
  | .between lo hi =>
    if hi < lo then CardInterval.exact 0
    else
      let gtLo := d.filterGtInterval lo
      let ltHi := d.filterLtInterval hi
      let eqLo := d.filterEqInterval (.num lo)
      let eqHi := d.filterEqInterval (.num hi)
      let est := min d.nonNullCount (min (gtLo.estimate + eqLo.estimate) (ltHi.estimate + eqHi.estimate))
      let hiBound := min d.nonNullCount (min (gtLo.upper + eqLo.upper) (ltHi.upper + eqHi.upper))
      CardInterval.ofBounds 0 est hiBound

/-- Estimate cardinality of a list of numeric ranges (e.g. an `IN`-list or disjunctive ranges)
using exact index dives when `ranges.length ≤ maxDiveRanges` and a fresh index is available,
falling back to histogram/distribution statistics past the budget. -/
def estimateRangesWithDive (idx? : Option SortedKeyIndex) (d : ColumnDistribution)
    (ranges : List NumericRange) (maxDiveRanges : Nat := 200) : CardInterval :=
  match idx? with
  | some idx =>
    if ranges.length ≤ maxDiveRanges && idx.provenance.isExactFresh then
      match ranges with
      | [] => CardInterval.exact 0
      | [r] => CardInterval.exact (idx.recordsInRange r)
      | _ =>
        let total := (ranges.map idx.recordsInRange).sum
        let capped := min idx.keys.length total
        CardInterval.ofBounds 0 capped capped
    else
      let ivs := ranges.map (estimateRangeFromDist d)
      let est := min d.nonNullCount (ivs.map (·.estimate)).sum
      let hi := min d.nonNullCount (ivs.map (·.upper)).sum
      CardInterval.ofBounds 0 est hi
  | none =>
    let ivs := ranges.map (estimateRangeFromDist d)
    let est := min d.nonNullCount (ivs.map (·.estimate)).sum
    let hi := min d.nonNullCount (ivs.map (·.upper)).sum
    CardInterval.ofBounds 0 est hi

theorem estimateRangesWithDive_wf (idx? : Option SortedKeyIndex) (d : ColumnDistribution)
    (ranges : List NumericRange) (maxDiveRanges : Nat) :
    (estimateRangesWithDive idx? d ranges maxDiveRanges).WF := by
  unfold estimateRangesWithDive
  cases idx? with
  | none => exact CardInterval.ofBounds_wf _ _ _
  | some idx =>
    by_cases h : (ranges.length ≤ maxDiveRanges && idx.provenance.isExactFresh) = true
    · simp only [h, ↓reduceIte]
      cases ranges with
      | nil => exact CardInterval.exact_wf 0
      | cons r rest =>
        cases rest with
        | nil => exact CardInterval.exact_wf _
        | cons _ _ => exact CardInterval.ofBounds_wf _ _ _
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      exact CardInterval.ofBounds_wf _ _ _

theorem estimateRangesWithDive_single_exact (t : Table) (col epoch : Nat)
    (d : ColumnDistribution) (r : NumericRange) {maxDiveRanges : Nat} (hbud : 1 ≤ maxDiveRanges) :
    let idx := SortedKeyIndex.build t col epoch
    estimateRangesWithDive (some idx) d [r] maxDiveRanges =
      CardInterval.exact (idx.recordsInRange r) := by
  dsimp only [estimateRangesWithDive, SortedKeyIndex.build, StatProvenance.isExactFresh]
  have hne : maxDiveRanges ≠ 0 := by omega
  simp [hne]

theorem estimateRangesWithDive_over_budget_uses_fallback (idx : SortedKeyIndex)
    (d : ColumnDistribution) (ranges : List NumericRange) {maxDiveRanges : Nat}
    (hover : maxDiveRanges < ranges.length) :
    estimateRangesWithDive (some idx) d ranges maxDiveRanges =
      estimateRangesWithDive none d ranges maxDiveRanges := by
  unfold estimateRangesWithDive
  have hle : ¬ ranges.length ≤ maxDiveRanges := Nat.not_le.mpr hover
  simp [hle]

/-- Stale or non-exact index snapshots fall back to histogram estimation and never claim exactness. -/
theorem estimateRangesWithDive_stale_uses_fallback (idx : SortedKeyIndex)
    (d : ColumnDistribution) (ranges : List NumericRange) (maxDiveRanges : Nat)
    (hstale : idx.provenance.isExactFresh = false) :
    estimateRangesWithDive (some idx) d ranges maxDiveRanges =
      estimateRangesWithDive none d ranges maxDiveRanges := by
  unfold estimateRangesWithDive
  simp [hstale]

/-- Single-range index dive on a fresh built index returns the exact SQL closed-range count. -/
theorem estimateRangesWithDive_between_exact_filter (t : Table) (col epoch : Nat)
    (d : ColumnDistribution) (lo hi : ℚ) {maxDiveRanges : Nat} (hbud : 1 ≤ maxDiveRanges) :
    let idx := SortedKeyIndex.build t col epoch
    (estimateRangesWithDive (some idx) d [.between lo hi] maxDiveRanges).Contains
      (t.filter (test (.and (.neg (.gt (.lit (.num lo)) (.col col)))
                             (.neg (.gt (.col col) (.lit (.num hi))))))).length := by
  dsimp only
  rw [estimateRangesWithDive_single_exact t col epoch d (.between lo hi) hbud]
  rw [← SortedKeyIndex.recordsInRange_between_eq_filter (SortedKeyIndex.build_represents t col epoch) lo hi]
  exact CardInterval.exact_contains _

end SummonDB.Statistics
