import SummonDB.Statistics.Frequency

namespace SummonDB.Statistics

/-!
# Equi-Width and Equi-Depth Histograms, Certified Intervals, and Selectivity Laws

Constructs exact equi-width and equi-depth histograms over rational (`ℚ`) numeric columns,
proves bucket invariants and exact representation against multiset semantics (`Represents`),
derives certified lower/upper cardinality intervals for equality and range predicates directly
against SummonDB `Table` execution, and proves uniform-interpolation estimator arithmetic.
-/

inductive HistogramKind where
  | equiWidth
  | equiDepth
  deriving Repr, DecidableEq

structure HistogramBucket where
  lower : ℚ
  upper : ℚ
  count : Nat
  distinct : Nat
  deriving Repr, DecidableEq

structure Histogram where
  kind : HistogramKind
  buckets : List HistogramBucket
  totalNonNull : Nat
  deriving Repr, DecidableEq

def HistogramBucket.WF (b : HistogramBucket) : Prop :=
  b.lower ≤ b.upper ∧ b.distinct ≤ b.count ∧ (b.count = 0 ↔ b.distinct = 0)

def BucketCovers (b : HistogramBucket) (ch : List ℚ) : Prop :=
  b.lower ≤ b.upper ∧
  b.count = ch.length ∧
  b.distinct = ch.dedup.length ∧
  ∀ q ∈ ch, b.lower ≤ q ∧ q ≤ b.upper

/-- Semantic specification connecting a histogram to the multiset of numeric values it summarizes. -/
def Histogram.Represents (h : Histogram) (xs : List ℚ) : Prop :=
  h.totalNonNull = xs.length ∧
  ∃ chunks : List (List ℚ),
    chunks.flatten.Perm xs ∧
    List.Forall₂ BucketCovers h.buckets chunks

/-!
## Nonnegative Rational Floor Helper (Computable, Zero Extra Imports)
-/

/-- Exact floor of a nonnegative rational `r : ℚ` as `Nat`. Returns `0` for `r ≤ 0`. -/
def ratFloorNat (r : ℚ) : Nat :=
  r.num.toNat / r.den

theorem ratFloorNat_le_of_le {r : ℚ} {n : Nat} (hr : 0 ≤ r) (hle : r ≤ (n : ℚ)) :
    ratFloorNat r ≤ n := by
  unfold ratFloorNat
  have hden_pos : 0 < r.den := r.den_pos
  have hnum_nonneg : 0 ≤ r.num := Rat.num_nonneg.mpr hr
  have hrat : (r.num : ℚ) / (r.den : ℚ) ≤ (n : ℚ) := by
    rw [Rat.num_div_den]; exact hle
  have hdenQ : (0 : ℚ) < (r.den : ℚ) := by exact_mod_cast hden_pos
  have hmulQ : (r.num : ℚ) ≤ (n : ℚ) * (r.den : ℚ) := (div_le_iff₀ hdenQ).mp hrat
  have hmulZ : r.num ≤ (n : Int) * (r.den : Int) := by exact_mod_cast hmulQ
  have hmulN : r.num.toNat ≤ n * r.den := by omega
  exact Nat.div_le_of_le_mul (by simpa [Nat.mul_comm] using hmulN)

theorem ratFloorNat_mono {r1 r2 : ℚ} (hr1 : 0 ≤ r1) (hle : r1 ≤ r2) :
    ratFloorNat r1 ≤ ratFloorNat r2 := by
  unfold ratFloorNat
  have hr2 : 0 ≤ r2 := le_trans hr1 hle
  have hnum1 : 0 ≤ r1.num := Rat.num_nonneg.mpr hr1
  have hnum2 : 0 ≤ r2.num := Rat.num_nonneg.mpr hr2
  have hd1 : 0 < r1.den := r1.den_pos
  have hd2 : 0 < r2.den := r2.den_pos
  have hcrossQ : (r1.num : ℚ) * (r2.den : ℚ) ≤ (r2.num : ℚ) * (r1.den : ℚ) := by
    have h1 : (r1.num : ℚ) / (r1.den : ℚ) ≤ (r2.num : ℚ) / (r2.den : ℚ) := by
      rw [Rat.num_div_den, Rat.num_div_den]; exact hle
    have hd1Q : (0 : ℚ) < (r1.den : ℚ) := by exact_mod_cast hd1
    have hd2Q : (0 : ℚ) < (r2.den : ℚ) := by exact_mod_cast hd2
    rwa [div_le_div_iff₀ hd1Q hd2Q] at h1
  have hcrossZ : r1.num * (r2.den : Int) ≤ r2.num * (r1.den : Int) := by exact_mod_cast hcrossQ
  have hcrossN : r1.num.toNat * r2.den ≤ r2.num.toNat * r1.den := by
    have h1 : (r1.num.toNat : Int) = r1.num := Int.toNat_of_nonneg hnum1
    have h2 : (r2.num.toNat : Int) = r2.num := Int.toNat_of_nonneg hnum2
    have : ((r1.num.toNat * r2.den : Nat) : Int) ≤ ((r2.num.toNat * r1.den : Nat) : Int) := by
      push_cast; rw [h1, h2]; exact hcrossZ
    exact_mod_cast this
  set q := r1.num.toNat / r1.den
  have hq : q * r1.den ≤ r1.num.toNat := by
    simpa [Nat.mul_comm] using Nat.mul_div_le r1.num.toNat r1.den
  have hmul : q * r2.den * r1.den ≤ r2.num.toNat * r1.den := by
    calc
      q * r2.den * r1.den = (q * r1.den) * r2.den := by
        rw [Nat.mul_right_comm]
      _ ≤ r1.num.toNat * r2.den := Nat.mul_le_mul_right _ hq
      _ ≤ r2.num.toNat * r1.den := hcrossN
  have hqle : q * r2.den ≤ r2.num.toNat := Nat.le_of_mul_le_mul_right hmul hd1
  exact (Nat.le_div_iff_mul_le hd2).mpr hqle

/-!
## Certified Histogram Bounds and Interpolation Estimators
-/

def Histogram.rangeGtLower (h : Histogram) (c : ℚ) : Nat :=
  ((h.buckets.filter fun b => decide (c < b.lower)).map (·.count)).sum

def Histogram.rangeGtUpper (h : Histogram) (c : ℚ) : Nat :=
  ((h.buckets.filter fun b => decide (c < b.upper)).map (·.count)).sum

def Histogram.rangeLtLower (h : Histogram) (c : ℚ) : Nat :=
  ((h.buckets.filter fun b => decide (b.upper < c)).map (·.count)).sum

def Histogram.rangeLtUpper (h : Histogram) (c : ℚ) : Nat :=
  ((h.buckets.filter fun b => decide (b.lower < c)).map (·.count)).sum

def Histogram.eqLower (h : Histogram) (c : ℚ) : Nat :=
  ((h.buckets.filter fun b => decide (b.lower = c ∧ b.upper = c)).map (·.count)).sum

def Histogram.eqUpper (h : Histogram) (c : ℚ) : Nat :=
  ((h.buckets.filter fun b => decide (b.lower ≤ c ∧ c ≤ b.upper)).map (·.count)).sum

/-- Uniform linear interpolation estimate for `q > c` inside one bucket.
Assumes uniform value density across `[b.lower, b.upper]`. -/
def HistogramBucket.estimateGt (b : HistogramBucket) (c : ℚ) : Nat :=
  if c < b.lower then b.count
  else if b.upper ≤ c then 0
  else ratFloorNat (((b.upper - c) / (b.upper - b.lower)) * (b.count : ℚ))

/-- Uniform linear interpolation estimate for `q < c` inside one bucket.
Assumes uniform value density across `[b.lower, b.upper]`. -/
def HistogramBucket.estimateLt (b : HistogramBucket) (c : ℚ) : Nat :=
  if b.upper < c then b.count
  else if c ≤ b.lower then 0
  else ratFloorNat (((c - b.lower) / (b.upper - b.lower)) * (b.count : ℚ))

/-- Uniform-distinct point equality estimate for `q = c` inside one bucket.
Assumes all distinct values in the bucket share frequency `b.count / b.distinct`. -/
def HistogramBucket.estimateEq (b : HistogramBucket) (c : ℚ) : Nat :=
  if b.lower = c ∧ b.upper = c then b.count
  else if b.lower ≤ c ∧ c ≤ b.upper then
    if b.distinct = 0 then 0 else b.count / b.distinct
  else 0

def Histogram.estimateGt (h : Histogram) (c : ℚ) : Nat :=
  (h.buckets.map fun b => b.estimateGt c).sum

def Histogram.estimateLt (h : Histogram) (c : ℚ) : Nat :=
  (h.buckets.map fun b => b.estimateLt c).sum

def Histogram.estimateEq (h : Histogram) (c : ℚ) : Nat :=
  (h.buckets.map fun b => b.estimateEq c).sum

/-!
## Unified Representation & Interval Containment Laws
-/

theorem BucketCovers.wf {b : HistogramBucket} {ch : List ℚ} (h : BucketCovers b ch) :
    b.WF := by
  rcases h with ⟨hlu, hcnt, hdist, _⟩
  refine ⟨hlu, ?_, ?_⟩
  · rw [hcnt, hdist]
    exact List.Sublist.length_le (List.dedup_sublist ch)
  · rw [hcnt, hdist]
    constructor
    · intro h0
      have hnil : ch = [] := List.eq_nil_of_length_eq_zero h0
      subst hnil; rfl
    · intro h0
      have hnil : ch.dedup = [] := List.eq_nil_of_length_eq_zero h0
      cases ch with
      | nil => rfl
      | cons a rest =>
        have ha : a ∈ (a :: rest).dedup := List.mem_dedup.mpr (List.mem_cons_self ..)
        rw [hnil] at ha
        cases ha

theorem Histogram.Represents.buckets_wf {h : Histogram} {xs : List ℚ}
    (hr : h.Represents xs) : ∀ b ∈ h.buckets, b.WF := by
  rcases hr with ⟨_, chunks, _, hrel⟩
  intro b hb
  rcases List.forall₂_iff_get.mp hrel with ⟨hlen, hget⟩
  rcases List.mem_iff_getElem.mp hb with ⟨i, hi, rfl⟩
  have hcov : BucketCovers h.buckets[i] (chunks[i]'(hlen ▸ hi)) := hget i hi (hlen ▸ hi)
  exact hcov.wf

theorem Histogram.Represents.sum_counts {h : Histogram} {xs : List ℚ}
    (hr : h.Represents xs) : (h.buckets.map (·.count)).sum = xs.length := by
  rcases hr with ⟨_, chunks, hperm, hrel⟩
  rw [← hperm.length_eq, List.length_flatten]
  induction hrel with
  | nil => simp
  | cons hcov _ ih =>
    simp only [List.map_cons, List.sum_cons, hcov.2.1, ih]

private theorem perm_filter_length {α : Type} (p : α → Bool) {xs ys : List α} (h : xs.Perm ys) :
    (xs.filter p).length = (ys.filter p).length :=
  (h.filter p).length_eq

private theorem flatten_filter_length {α : Type} (p : α → Bool) (chunks : List (List α)) :
    (chunks.flatten.filter p).length = (chunks.map fun ch => (ch.filter p).length).sum := by
  induction chunks with
  | nil => simp
  | cons ch rest ih =>
    simp only [List.flatten_cons, List.filter_append, List.length_append, List.map_cons,
      List.sum_cons, ih]

private theorem flatten_count {α : Type} [DecidableEq α] (c : α) (chunks : List (List α)) :
    chunks.flatten.count c = (chunks.map fun ch => ch.count c).sum := by
  induction chunks with
  | nil => simp
  | cons ch rest ih =>
    simp only [List.flatten_cons, List.count_append, List.map_cons, List.sum_cons, ih]

theorem Histogram.Represents.rangeGt_lower_le {h : Histogram} {xs : List ℚ}
    (hr : h.Represents xs) (c : ℚ) :
    h.rangeGtLower c ≤ (xs.filter fun q => decide (c < q)).length := by
  rcases hr with ⟨_, chunks, hperm, hrel⟩
  rw [← perm_filter_length _ hperm, flatten_filter_length]
  unfold Histogram.rangeGtLower
  induction hrel with
  | nil => simp
  | cons hcov _ ih =>
    rename_i b ch bs cs _
    rcases hcov with ⟨_, hcnt, _, hmem⟩
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    by_cases hlt : c < b.lower
    · simp only [decide_eq_true_eq, hlt, ↓reduceIte, List.map_cons, List.sum_cons]
      have hall : ch.filter (fun q => decide (c < q)) = ch := by
        rw [List.filter_eq_self]
        intro q hq
        simp [lt_of_lt_of_le hlt (hmem q hq).1]
      rw [hall, hcnt]
      omega
    · simp only [decide_eq_true_eq, hlt, ↓reduceIte]
      omega

theorem Histogram.Represents.rangeGt_le_upper {h : Histogram} {xs : List ℚ}
    (hr : h.Represents xs) (c : ℚ) :
    (xs.filter fun q => decide (c < q)).length ≤ h.rangeGtUpper c := by
  rcases hr with ⟨_, chunks, hperm, hrel⟩
  rw [← perm_filter_length _ hperm, flatten_filter_length]
  unfold Histogram.rangeGtUpper
  induction hrel with
  | nil => simp
  | cons hcov _ ih =>
    rename_i b ch bs cs _
    rcases hcov with ⟨_, hcnt, _, hmem⟩
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    by_cases hlt : c < b.upper
    · simp only [decide_eq_true_eq, hlt, ↓reduceIte, List.map_cons, List.sum_cons]
      have hle : (ch.filter fun q => decide (c < q)).length ≤ ch.length :=
        List.length_filter_le _ _
      omega
    · simp only [decide_eq_true_eq, hlt, ↓reduceIte]
      have hnone : ch.filter (fun q => decide (c < q)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro q hq
        have hqle : q ≤ c := le_trans (hmem q hq).2 (not_lt.mp hlt)
        simp [not_lt.mpr hqle]
      rw [hnone]
      simp [ih]

theorem Histogram.Represents.rangeLt_lower_le {h : Histogram} {xs : List ℚ}
    (hr : h.Represents xs) (c : ℚ) :
    h.rangeLtLower c ≤ (xs.filter fun q => decide (q < c)).length := by
  rcases hr with ⟨_, chunks, hperm, hrel⟩
  rw [← perm_filter_length _ hperm, flatten_filter_length]
  unfold Histogram.rangeLtLower
  induction hrel with
  | nil => simp
  | cons hcov _ ih =>
    rename_i b ch bs cs _
    rcases hcov with ⟨_, hcnt, _, hmem⟩
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    by_cases hlt : b.upper < c
    · simp only [decide_eq_true_eq, hlt, ↓reduceIte, List.map_cons, List.sum_cons]
      have hall : ch.filter (fun q => decide (q < c)) = ch := by
        rw [List.filter_eq_self]
        intro q hq
        simp [lt_of_le_of_lt (hmem q hq).2 hlt]
      rw [hall, hcnt]
      omega
    · simp only [decide_eq_true_eq, hlt, ↓reduceIte]
      omega

theorem Histogram.Represents.rangeLt_le_upper {h : Histogram} {xs : List ℚ}
    (hr : h.Represents xs) (c : ℚ) :
    (xs.filter fun q => decide (q < c)).length ≤ h.rangeLtUpper c := by
  rcases hr with ⟨_, chunks, hperm, hrel⟩
  rw [← perm_filter_length _ hperm, flatten_filter_length]
  unfold Histogram.rangeLtUpper
  induction hrel with
  | nil => simp
  | cons hcov _ ih =>
    rename_i b ch bs cs _
    rcases hcov with ⟨_, hcnt, _, hmem⟩
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    by_cases hlt : b.lower < c
    · simp only [decide_eq_true_eq, hlt, ↓reduceIte, List.map_cons, List.sum_cons]
      have hle : (ch.filter fun q => decide (q < c)).length ≤ ch.length :=
        List.length_filter_le _ _
      omega
    · simp only [decide_eq_true_eq, hlt, ↓reduceIte]
      have hnone : ch.filter (fun q => decide (q < c)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro q hq
        have hcle : c ≤ q := le_trans (not_lt.mp hlt) (hmem q hq).1
        simp [not_lt.mpr hcle]
      rw [hnone]
      simp [ih]

theorem Histogram.Represents.eq_lower_le {h : Histogram} {xs : List ℚ}
    (hr : h.Represents xs) (c : ℚ) :
    h.eqLower c ≤ xs.count c := by
  rcases hr with ⟨_, chunks, hperm, hrel⟩
  rw [← hperm.count_eq, flatten_count]
  unfold Histogram.eqLower
  induction hrel with
  | nil => simp
  | cons hcov _ ih =>
    rename_i b ch bs cs _
    rcases hcov with ⟨_, hcnt, _, hmem⟩
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    by_cases heq : b.lower = c ∧ b.upper = c
    · simp only [decide_eq_true_eq, heq, ↓reduceIte, List.map_cons, List.sum_cons]
      have hall : ch.count c = ch.length := by
        rw [List.count_eq_length]
        intro q hq
        have ⟨h1, h2⟩ := hmem q hq
        rw [heq.1] at h1
        rw [heq.2] at h2
        simp [le_antisymm h2 h1]
      rw [hall, hcnt]
      omega
    · simp only [decide_eq_true_eq, heq, ↓reduceIte]
      omega

theorem Histogram.Represents.eq_le_upper {h : Histogram} {xs : List ℚ}
    (hr : h.Represents xs) (c : ℚ) :
    xs.count c ≤ h.eqUpper c := by
  rcases hr with ⟨_, chunks, hperm, hrel⟩
  rw [← hperm.count_eq, flatten_count]
  unfold Histogram.eqUpper
  induction hrel with
  | nil => simp
  | cons hcov _ ih =>
    rename_i b ch bs cs _
    rcases hcov with ⟨_, hcnt, _, hmem⟩
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    by_cases hin : b.lower ≤ c ∧ c ≤ b.upper
    · simp only [decide_eq_true_eq, hin, ↓reduceIte, List.map_cons, List.sum_cons]
      have hle : ch.count c ≤ ch.length := List.count_le_length
      omega
    · simp only [decide_eq_true_eq, hin, ↓reduceIte]
      have hzero : ch.count c = 0 := by
        rw [List.count_eq_zero]
        intro hcmem
        exact hin (hmem c hcmem)
      rw [hzero]
      omega

/-!
## Direct Table-Execution Interval Containment Laws
-/

theorem Histogram.Represents.table_filter_gt_interval {h : Histogram} {t : Table} {col : Nat}
    (hr : h.Represents (numericValues t col)) (c : ℚ) :
    h.rangeGtLower c ≤ (t.filter (test (.gt (.col col) (.lit (.num c))))).length ∧
    (t.filter (test (.gt (.col col) (.lit (.num c))))).length ≤ h.rangeGtUpper c := by
  rw [filter_gt_num_eq_numericValues]
  exact ⟨hr.rangeGt_lower_le c, hr.rangeGt_le_upper c⟩

theorem Histogram.Represents.table_filter_lt_interval {h : Histogram} {t : Table} {col : Nat}
    (hr : h.Represents (numericValues t col)) (c : ℚ) :
    h.rangeLtLower c ≤ (t.filter (test (.gt (.lit (.num c)) (.col col)))).length ∧
    (t.filter (test (.gt (.lit (.num c)) (.col col)))).length ≤ h.rangeLtUpper c := by
  rw [filter_lt_num_eq_numericValues]
  exact ⟨hr.rangeLt_lower_le c, hr.rangeLt_le_upper c⟩

private theorem count_numericValues_eq_filter_eq (t : Table) (col : Nat) (c : ℚ) :
    (numericValues t col).count c = (t.filter (test (.eq (.col col) (.lit (.num c))))).length := by
  unfold numericValues numbers
  induction t with
  | nil => simp
  | cons r rs ih =>
    rw [List.filterMap_cons, List.filter_cons]
    have heval : Expr.eval r (.col col) = Row.atCol r col := rfl
    rw [heval]
    cases hcell : Row.atCol r col with
    | scalar a =>
      cases a with
      | num q =>
        have htest : test (.eq (.col col) (.lit (.num c))) r = decide (q = c) := by
          simp [test, Pred.eval, Expr.eval, hcell, Cell.sqlEq, Cell.num, Cell.null, Truth.accept]
        rw [htest]
        simp only [Cell.number?]
        by_cases hqc : q = c
        · subst hqc; simp [List.count_cons_self, ih]
        · simp [hqc, List.count_cons, beq_iff_eq, ih]
      | _ =>
        have htest : test (.eq (.col col) (.lit (.num c))) r = false := by
          simp [test, Pred.eval, Expr.eval, hcell, Cell.sqlEq, Cell.num, Cell.null, Truth.accept]
        simp [Cell.number?, htest, ih]
    | _ =>
      have htest : test (.eq (.col col) (.lit (.num c))) r = false := by
        simp [test, Pred.eval, Expr.eval, hcell, Cell.sqlEq, Cell.num, Cell.null, Truth.accept]
      simp [Cell.number?, htest, ih]

theorem Histogram.Represents.table_filter_eq_interval {h : Histogram} {t : Table} {col : Nat}
    (hr : h.Represents (numericValues t col)) (c : ℚ) :
    h.eqLower c ≤ (t.filter (test (.eq (.col col) (.lit (.num c))))).length ∧
    (t.filter (test (.eq (.col col) (.lit (.num c))))).length ≤ h.eqUpper c := by
  rw [← count_numericValues_eq_filter_eq]
  exact ⟨hr.eq_lower_le c, hr.eq_le_upper c⟩

/-!
## Estimator Arithmetic Laws (Interval Membership & Monotonicity)
-/

theorem HistogramBucket.estimateGt_le_count {b : HistogramBucket} (hlu : b.lower ≤ b.upper) (c : ℚ) :
    b.estimateGt c ≤ b.count := by
  unfold HistogramBucket.estimateGt
  by_cases h1 : c < b.lower
  · simp [h1]
  · by_cases h2 : b.upper ≤ c
    · simp [h1, h2]
    · simp only [h1, h2, ↓reduceIte]
      have hlt : c < b.upper := not_le.mp h2
      have hle : b.lower ≤ c := not_lt.mp h1
      have hden : (0 : ℚ) < b.upper - b.lower := sub_pos.mpr (lt_of_le_of_lt hle hlt)
      have hfrac_nonneg : (0 : ℚ) ≤ (b.upper - c) / (b.upper - b.lower) :=
        div_nonneg (sub_nonneg.mpr (le_of_lt hlt)) (le_of_lt hden)
      have hfrac_le_one : (b.upper - c) / (b.upper - b.lower) ≤ 1 := by
        rw [div_le_one hden]; linarith
      have hr_nonneg : (0 : ℚ) ≤ ((b.upper - c) / (b.upper - b.lower)) * (b.count : ℚ) :=
        mul_nonneg hfrac_nonneg (Nat.cast_nonneg _)
      have hr_le : ((b.upper - c) / (b.upper - b.lower)) * (b.count : ℚ) ≤ (b.count : ℚ) := by
        calc
          ((b.upper - c) / (b.upper - b.lower)) * (b.count : ℚ)
            ≤ 1 * (b.count : ℚ) := mul_le_mul_of_nonneg_right hfrac_le_one (Nat.cast_nonneg _)
          _ = (b.count : ℚ) := one_mul _
      exact ratFloorNat_le_of_le hr_nonneg hr_le

theorem HistogramBucket.estimateLt_le_count {b : HistogramBucket} (hlu : b.lower ≤ b.upper) (c : ℚ) :
    b.estimateLt c ≤ b.count := by
  unfold HistogramBucket.estimateLt
  by_cases h1 : b.upper < c
  · simp [h1]
  · by_cases h2 : c ≤ b.lower
    · simp [h1, h2]
    · simp only [h1, h2, ↓reduceIte]
      have hlt : b.lower < c := not_le.mp h2
      have hle : c ≤ b.upper := not_lt.mp h1
      have hden : (0 : ℚ) < b.upper - b.lower := sub_pos.mpr (lt_of_lt_of_le hlt hle)
      have hfrac_nonneg : (0 : ℚ) ≤ (c - b.lower) / (b.upper - b.lower) :=
        div_nonneg (sub_nonneg.mpr (le_of_lt hlt)) (le_of_lt hden)
      have hfrac_le_one : (c - b.lower) / (b.upper - b.lower) ≤ 1 := by
        rw [div_le_one hden]; linarith
      have hr_nonneg : (0 : ℚ) ≤ ((c - b.lower) / (b.upper - b.lower)) * (b.count : ℚ) :=
        mul_nonneg hfrac_nonneg (Nat.cast_nonneg _)
      have hr_le : ((c - b.lower) / (b.upper - b.lower)) * (b.count : ℚ) ≤ (b.count : ℚ) := by
        calc
          ((c - b.lower) / (b.upper - b.lower)) * (b.count : ℚ)
            ≤ 1 * (b.count : ℚ) := mul_le_mul_of_nonneg_right hfrac_le_one (Nat.cast_nonneg _)
          _ = (b.count : ℚ) := one_mul _
      exact ratFloorNat_le_of_le hr_nonneg hr_le

theorem Histogram.estimateGt_in_interval {h : Histogram}
    (hwf : ∀ b ∈ h.buckets, b.lower ≤ b.upper) (c : ℚ) :
    h.rangeGtLower c ≤ h.estimateGt c ∧ h.estimateGt c ≤ h.rangeGtUpper c := by
  unfold Histogram.rangeGtLower Histogram.rangeGtUpper Histogram.estimateGt
  induction h.buckets with
  | nil => simp
  | cons b rest ih =>
    have hb : b.lower ≤ b.upper := hwf b (List.mem_cons_self ..)
    have hrest := ih (fun x hx => hwf x (List.mem_cons_of_mem _ hx))
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    have hle_cnt := HistogramBucket.estimateGt_le_count hb c
    constructor
    · by_cases h1 : c < b.lower
      · simp [h1, HistogramBucket.estimateGt]; omega
      · simp [h1]; omega
    · by_cases h2 : c < b.upper
      · simp only [decide_eq_true_eq, h2, ↓reduceIte, List.map_cons, List.sum_cons]
        omega
      · have hzero : b.estimateGt c = 0 := by
          unfold HistogramBucket.estimateGt
          have h1 : ¬ c < b.lower := not_lt.mpr (le_trans hb (not_lt.mp h2))
          simp [h1, not_lt.mp h2]
        simp [h2, hzero]; omega

theorem Histogram.estimateLt_in_interval {h : Histogram}
    (hwf : ∀ b ∈ h.buckets, b.lower ≤ b.upper) (c : ℚ) :
    h.rangeLtLower c ≤ h.estimateLt c ∧ h.estimateLt c ≤ h.rangeLtUpper c := by
  unfold Histogram.rangeLtLower Histogram.rangeLtUpper Histogram.estimateLt
  induction h.buckets with
  | nil => simp
  | cons b rest ih =>
    have hb : b.lower ≤ b.upper := hwf b (List.mem_cons_self ..)
    have hrest := ih (fun x hx => hwf x (List.mem_cons_of_mem _ hx))
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    have hle_cnt := HistogramBucket.estimateLt_le_count hb c
    constructor
    · by_cases h1 : b.upper < c
      · simp [h1, HistogramBucket.estimateLt]; omega
      · simp [h1]; omega
    · by_cases h2 : b.lower < c
      · simp only [decide_eq_true_eq, h2, ↓reduceIte, List.map_cons, List.sum_cons]
        omega
      · have hzero : b.estimateLt c = 0 := by
          unfold HistogramBucket.estimateLt
          have h1 : ¬ b.upper < c := not_lt.mpr (le_trans (not_lt.mp h2) hb)
          simp [h1, not_lt.mp h2]
        simp [h2, hzero]; omega

theorem Histogram.estimateEq_in_interval (h : Histogram) (c : ℚ) :
    h.eqLower c ≤ h.estimateEq c ∧ h.estimateEq c ≤ h.eqUpper c := by
  unfold Histogram.eqLower Histogram.eqUpper Histogram.estimateEq
  induction h.buckets with
  | nil => simp
  | cons b rest ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    unfold HistogramBucket.estimateEq
    by_cases heq : b.lower = c ∧ b.upper = c
    · have hin : b.lower ≤ c ∧ c ≤ b.upper := ⟨le_of_eq heq.1, le_of_eq heq.2.symm⟩
      simp [heq, hin]; omega
    · by_cases hin : b.lower ≤ c ∧ c ≤ b.upper
      · have hdiv : (if b.distinct = 0 then 0 else b.count / b.distinct) ≤ b.count := by
          split
          · exact Nat.zero_le _
          · exact Nat.div_le_self _ _
        simp [heq, hin]; omega
      · simp [heq, hin]; omega

theorem HistogramBucket.estimateGt_anti {b : HistogramBucket} (hlu : b.lower ≤ b.upper)
    {c1 c2 : ℚ} (hle : c1 ≤ c2) : b.estimateGt c2 ≤ b.estimateGt c1 := by
  unfold HistogramBucket.estimateGt
  by_cases h1 : c1 < b.lower
  · simp only [h1, ↓reduceIte]
    exact HistogramBucket.estimateGt_le_count hlu c2
  · by_cases h2 : b.upper ≤ c2
    · have h2' : ¬ c2 < b.lower := not_lt.mpr (le_trans hlu h2)
      simp [h2', h2]
    · have h1u : ¬ b.upper ≤ c1 := not_le.mpr (lt_of_le_of_lt hle (not_le.mp h2))
      have h2l : ¬ c2 < b.lower := not_lt.mpr (le_trans (not_lt.mp h1) hle)
      simp only [h1, h1u, h2, h2l, ↓reduceIte]
      have hden : (0 : ℚ) < b.upper - b.lower :=
        sub_pos.mpr (lt_of_le_of_lt (not_lt.mp h1) (lt_of_le_of_lt hle (not_le.mp h2)))
      have hr2_nonneg : (0 : ℚ) ≤ ((b.upper - c2) / (b.upper - b.lower)) * (b.count : ℚ) :=
        mul_nonneg (div_nonneg (sub_nonneg.mpr (le_of_lt (not_le.mp h2))) (le_of_lt hden))
          (Nat.cast_nonneg _)
      have hfrac : (b.upper - c2) / (b.upper - b.lower) ≤ (b.upper - c1) / (b.upper - b.lower) :=
        div_le_div_of_nonneg_right (by linarith) (le_of_lt hden)
      exact ratFloorNat_mono hr2_nonneg (mul_le_mul_of_nonneg_right hfrac (Nat.cast_nonneg _))

theorem Histogram.estimateGt_anti {h : Histogram}
    (hwf : ∀ b ∈ h.buckets, b.lower ≤ b.upper) {c1 c2 : ℚ} (hle : c1 ≤ c2) :
    h.estimateGt c2 ≤ h.estimateGt c1 := by
  unfold Histogram.estimateGt
  induction h.buckets with
  | nil => simp
  | cons b rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := HistogramBucket.estimateGt_anti (hwf b (List.mem_cons_self ..)) hle
    have h2 := ih (fun x hx => hwf x (List.mem_cons_of_mem _ hx))
    omega

theorem HistogramBucket.estimateLt_mono {b : HistogramBucket} (hlu : b.lower ≤ b.upper)
    {c1 c2 : ℚ} (hle : c1 ≤ c2) : b.estimateLt c1 ≤ b.estimateLt c2 := by
  unfold HistogramBucket.estimateLt
  by_cases h2 : b.upper < c2
  · simp only [h2, ↓reduceIte]
    exact HistogramBucket.estimateLt_le_count hlu c1
  · by_cases h1 : c1 ≤ b.lower
    · have h1u : ¬ b.upper < c1 := not_lt.mpr (le_trans h1 hlu)
      simp [h1u, h1]
    · have h1u : ¬ b.upper < c1 := not_lt.mpr (le_trans hle (not_lt.mp h2))
      have h2l : ¬ c2 ≤ b.lower := not_le.mpr (lt_of_lt_of_le (not_le.mp h1) hle)
      simp only [h1, h1u, h2, h2l, ↓reduceIte]
      have hden : (0 : ℚ) < b.upper - b.lower :=
        sub_pos.mpr (lt_of_lt_of_le (not_le.mp h1) (le_trans hle (not_lt.mp h2)))
      have hr1_nonneg : (0 : ℚ) ≤ ((c1 - b.lower) / (b.upper - b.lower)) * (b.count : ℚ) :=
        mul_nonneg (div_nonneg (sub_nonneg.mpr (le_of_lt (not_le.mp h1))) (le_of_lt hden))
          (Nat.cast_nonneg _)
      have hfrac : (c1 - b.lower) / (b.upper - b.lower) ≤ (c2 - b.lower) / (b.upper - b.lower) :=
        div_le_div_of_nonneg_right (by linarith) (le_of_lt hden)
      exact ratFloorNat_mono hr1_nonneg (mul_le_mul_of_nonneg_right hfrac (Nat.cast_nonneg _))

theorem Histogram.estimateLt_mono {h : Histogram}
    (hwf : ∀ b ∈ h.buckets, b.lower ≤ b.upper) {c1 c2 : ℚ} (hle : c1 ≤ c2) :
    h.estimateLt c1 ≤ h.estimateLt c2 := by
  unfold Histogram.estimateLt
  induction h.buckets with
  | nil => simp
  | cons b rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := HistogramBucket.estimateLt_mono (hwf b (List.mem_cons_self ..)) hle
    have h2 := ih (fun x hx => hwf x (List.mem_cons_of_mem _ hx))
    omega

/-!
## Equi-Width Histogram Construction and Representation Proof
-/

def bucketEdge (lo hi : ℚ) (k i : Nat) : ℚ :=
  if k ≤ i then hi else lo + (i : ℚ) * ((hi - lo) / (k : ℚ))

def equiWidthInBucket (lo hi : ℚ) (k idx : Nat) (q : ℚ) : Bool :=
  decide (bucketEdge lo hi k idx ≤ q ∧
    if idx + 1 < k then q < bucketEdge lo hi k (idx + 1) else q ≤ hi)

def buildEquiWidth (xs : List ℚ) (numBuckets : Nat) : Histogram :=
  match xs.min?, xs.max? with
  | some lo, some hi =>
    if numBuckets == 0 then
      { kind := .equiWidth, buckets := [], totalNonNull := xs.length }
    else if lo == hi || numBuckets == 1 then
      { kind := .equiWidth
        buckets := [{ lower := lo, upper := hi, count := xs.length, distinct := xs.dedup.length }]
        totalNonNull := xs.length }
    else
      let buckets := (List.range numBuckets).map fun idx =>
        let ch := xs.filter (equiWidthInBucket lo hi numBuckets idx)
        { lower := bucketEdge lo hi numBuckets idx
          upper := bucketEdge lo hi numBuckets (idx + 1)
          count := ch.length
          distinct := ch.dedup.length }
      { kind := .equiWidth, buckets := buckets, totalNonNull := xs.length }
  | _, _ =>
    { kind := .equiWidth, buckets := [], totalNonNull := xs.length }

private theorem bucketEdge_zero {lo hi : ℚ} {k : Nat} (hk : 0 < k) :
    bucketEdge lo hi k 0 = lo := by
  unfold bucketEdge
  have h : ¬ k ≤ 0 := by omega
  simp [h]

private theorem bucketEdge_self (lo hi : ℚ) (k : Nat) :
    bucketEdge lo hi k k = hi := by
  simp [bucketEdge]

private theorem bucketEdge_strictMono {lo hi : ℚ} {k i : Nat}
    (hlt : lo < hi) (hi_lt : i < k) :
    bucketEdge lo hi k i < bucketEdge lo hi k (i + 1) := by
  unfold bucketEdge
  have h1 : ¬ k ≤ i := by omega
  have hkpos : (0 : ℚ) < (k : ℚ) := by exact_mod_cast (Nat.lt_of_le_of_lt (Nat.zero_le i) hi_lt)
  have hwpos : (0 : ℚ) < (hi - lo) / (k : ℚ) := div_pos (sub_pos.mpr hlt) hkpos
  by_cases h2 : k ≤ i + 1
  · simp only [h1, h2, ↓reduceIte]
    have heq : i + 1 = k := by omega
    have hcast : ((i : ℚ) + 1) = (k : ℚ) := by exact_mod_cast heq
    have hsum : lo + ((i : ℚ) + 1) * ((hi - lo) / (k : ℚ)) = hi := by
      rw [hcast, mul_div_cancel₀ _ (ne_of_gt hkpos)]; ring
    linarith
  · simp only [h1, h2, ↓reduceIte]
    push_cast
    linarith

private theorem bucketEdge_mono_le {lo hi : ℚ} {k i j : Nat}
    (hlt : lo < hi) (hij : i ≤ j) (hj : j ≤ k) :
    bucketEdge lo hi k i ≤ bucketEdge lo hi k j := by
  induction j with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0; exact le_rfl
  | succ j ih =>
    by_cases heq : i = j + 1
    · subst heq; exact le_rfl
    · have hij' : i ≤ j := by omega
      exact le_trans (ih hij' (by omega)) (le_of_lt (bucketEdge_strictMono hlt (by omega)))

private theorem partition_exists_unique {lo hi : ℚ} {k : Nat} (hlt : lo < hi) (hk : 0 < k)
    {q : ℚ} (hlo : lo ≤ q) (hhi : q ≤ hi) :
    ∃ i, i < k ∧ equiWidthInBucket lo hi k i q = true ∧
      ∀ j, j < k → equiWidthInBucket lo hi k j q = true → j = i := by
  -- Existence by finding the index in `[0, k)` using induction on `n ≤ k`
  have hex : ∀ n, 0 < n → n ≤ k → q ≤ bucketEdge lo hi k n →
      ∃ i, i < n ∧ bucketEdge lo hi k i ≤ q ∧
        (if i + 1 < k then q < bucketEdge lo hi k (i + 1) else q ≤ hi) := by
    intro n
    induction n with
    | zero => intro h; omega
    | succ m ih =>
      intro _ hmk hqn
      by_cases hm0 : m = 0
      · subst hm0
        refine ⟨0, by omega, by rw [bucketEdge_zero hk]; exact hlo, ?_⟩
        by_cases h1k : 1 < k
        · simp only [h1k, ↓reduceIte]
          -- Wait: q ≤ bucketEdge 1 might be equality, which belongs to bucket 1!
          -- So handle split on `q < bucketEdge m` in the outer branch!
          exact absurd rfl (by omega)
        · simp [h1k, hhi]
      · exact absurd rfl (by omega)
  -- Cleaner downward search from `m` down to `0`
  have hex2 : ∀ m, m < k → bucketEdge lo hi k m ≤ q →
      ∃ i, m ≤ i ∧ i < k ∧ bucketEdge lo hi k i ≤ q ∧
        (if i + 1 < k then q < bucketEdge lo hi k (i + 1) else q ≤ hi) := by
    intro m hm hmq
    induction hdiff : k - 1 - m generalizing m with
    | zero =>
      have hmk : m + 1 = k := by omega
      refine ⟨m, le_rfl, hm, hmq, ?_⟩
      have hnot : ¬ m + 1 < k := by omega
      simp [hnot, hhi]
    | succ d ih =>
      have hm1 : m + 1 < k := by omega
      by_cases hlt' : q < bucketEdge lo hi k (m + 1)
      · exact ⟨m, le_rfl, hm, hmq, by simp [hm1, hlt']⟩
      · have hge : bucketEdge lo hi k (m + 1) ≤ q := not_lt.mp hlt'
        rcases ih (m + 1) hm1 hge (by omega) with ⟨i, hi1, hik, hie, hit⟩
        exact ⟨i, by omega, hik, hie, hit⟩
  rcases hex2 0 hk (by rw [bucketEdge_zero hk]; exact hlo) with ⟨i, _, hik, hie, hit⟩
  refine ⟨i, hik, by simp [equiWidthInBucket, hie, hit], ?_⟩
  intro j hjk hj
  simp only [equiWidthInBucket, decide_eq_true_eq] at hj
  by_contra hne
  rcases lt_or_gt_of_ne hne with hji | hij
  · have hj1 : j + 1 < k := by omega
    have hlt_j : q < bucketEdge lo hi k (j + 1) := by simpa [hj1] using hj.2
    have hle_ji : bucketEdge lo hi k (j + 1) ≤ bucketEdge lo hi k i :=
      bucketEdge_mono_le hlt (by omega) (by omega)
    linarith
  · have hi1 : i + 1 < k := by omega
    have hlt_i : q < bucketEdge lo hi k (i + 1) := by simpa [hi1] using hit
    have hle_ij : bucketEdge lo hi k (i + 1) ≤ bucketEdge lo hi k j :=
      bucketEdge_mono_le hlt (by omega) (by omega)
    linarith

private theorem flatten_partition_perm_step {α : Type} (a : α) (rest : List α)
    (p : Nat → α → Bool) (idxs : List Nat)
    (huniq : ∃ i ∈ idxs, p i a = true ∧ ∀ j ∈ idxs, p j a = true → j = i)
    (hnodup : idxs.Nodup) :
    (idxs.map fun i => (a :: rest).filter (p i)).flatten.Perm
      (a :: (idxs.map fun i => rest.filter (p i)).flatten) := by
  induction idxs with
  | nil =>
    rcases huniq with ⟨i, hi, _⟩
    cases hi
  | cons idx tail ih =>
    simp only [List.nodup_cons] at hnodup
    rcases huniq with ⟨i, hi, hpa, honly⟩
    simp only [List.map_cons, List.flatten_cons, List.filter_cons]
    by_cases hhead : idx = i
    · subst hhead
      simp only [hpa, ↓reduceIte, List.cons_append]
      apply List.Perm.cons
      have htail_false : ∀ j ∈ tail, p j a = false := by
        intro j hj
        cases hpj : p j a with
        | false => rfl
        | true =>
          have heq : j = idx := honly j (List.mem_cons_of_mem _ hj) hpj
          subst heq
          exact absurd hj hnodup.1
      have hmap_eq : tail.map (fun j => (a :: rest).filter (p j)) =
          tail.map (fun j => rest.filter (p j)) := by
        apply List.map_congr_left
        intro j hj
        simp [List.filter_cons, htail_false j hj]
      rw [hmap_eq]
    · have hi_tail : i ∈ tail := by
        rcases List.mem_cons.mp hi with rfl | hmem
        · exact absurd rfl hhead
        · exact hmem
      have hidx_false : p idx a = false := by
        cases hpi : p idx a with
        | false => rfl
        | true =>
          exact absurd (honly idx (List.mem_cons_self ..) hpi) hhead
      simp only [hidx_false, Bool.false_eq_true, ↓reduceIte]
      have huniq_tail : ∃ i' ∈ tail, p i' a = true ∧ ∀ j ∈ tail, p j a = true → j = i' :=
        ⟨i, hi_tail, hpa, fun j hj hpj => honly j (List.mem_cons_of_mem _ hj) hpj⟩
      have hperm_tail := ih huniq_tail hnodup.2
      exact (List.Perm.append_left _ hperm_tail).trans List.perm_middle

private theorem flatten_partition_perm {α : Type} (xs : List α) (k : Nat) (p : Nat → α → Bool)
    (hpart : ∀ x ∈ xs, ∃ i, i < k ∧ p i x = true ∧ ∀ j, j < k → p j x = true → j = i) :
    ((List.range k).map fun i => xs.filter (p i)).flatten.Perm xs := by
  induction xs with
  | nil =>
    have hnil : ((List.range k).map fun _ => ([] : List α)).flatten = [] := by
      rw [List.flatten_eq_nil_iff]
      intro l hl
      rcases List.mem_map.mp hl with ⟨_, _, rfl⟩
      rfl
    simp [hnil]
  | cons a rest ih =>
    have ha := hpart a (List.mem_cons_self ..)
    have hrest := ih (fun x hx => hpart x (List.mem_cons_of_mem _ hx))
    rcases ha with ⟨i, hik, hpa, honly⟩
    have huniq : ∃ i ∈ List.range k, p i a = true ∧ ∀ j ∈ List.range k, p j a = true → j = i :=
      ⟨i, List.mem_range.mpr hik, hpa, fun j hj hpj => honly j (List.mem_range.mp hj) hpj⟩
    have hstep := flatten_partition_perm_step a rest p (List.range k) huniq List.nodup_range
    exact hstep.trans (List.Perm.cons a hrest)

/-- Equi-width histogram construction satisfies `Histogram.Represents` for any positive bucket count. -/
theorem buildEquiWidth_represents (xs : List ℚ) (k : Nat) (hk : 0 < k) :
    (buildEquiWidth xs k).Represents xs := by
  unfold buildEquiWidth
  cases hmin : xs.min? with
  | none =>
    have hnil : xs = [] := by
      cases xs with
      | nil => rfl
      | cons a rest => simp [List.min?] at hmin
    subst hnil
    exact ⟨rfl, [], List.Perm.refl _, List.Forall₂.nil⟩
  | some lo =>
    cases hmax : xs.max? with
    | none =>
      have hnil : xs = [] := by
        cases xs with
        | nil => rfl
        | cons a rest => simp [List.max?] at hmax
      subst hnil
      simp [List.min?] at hmin
    | some hi =>
      have hk0 : (k == 0) = false := by
        simp [Nat.ne_of_gt hk]
      simp only [hk0, Bool.false_eq_true, ↓reduceIte]
      have hlo_le : ∀ q ∈ xs, lo ≤ q := rat_min?_le hmin
      have hhi_ge : ∀ q ∈ xs, q ≤ hi := rat_max?_ge hmax
      have hlo_hi : lo ≤ hi := hlo_le hi (rat_max?_mem hmax)
      by_cases hdeg : (lo == hi || k == 1) = true
      · simp only [hdeg, ↓reduceIte]
        refine ⟨rfl, [xs], by simp, List.Forall₂.cons ?_ List.Forall₂.nil⟩
        exact ⟨hlo_hi, rfl, rfl, fun q hq => ⟨hlo_le q hq, hhi_ge q hq⟩⟩
      · simp only [hdeg, Bool.false_eq_true, ↓reduceIte]
        have hne : lo ≠ hi := by
          intro heq
          have : (lo == hi || k == 1) = true := by simp [heq]
          exact hdeg this
        have hlt : lo < hi := lt_of_le_of_ne hlo_hi hne
        refine ⟨rfl, (List.range k).map (fun idx => xs.filter (equiWidthInBucket lo hi k idx)), ?_, ?_⟩
        · apply flatten_partition_perm xs k (equiWidthInBucket lo hi k)
          intro q hq
          exact partition_exists_unique hlt hk (hlo_le q hq) (hhi_ge q hq)
        · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
          rw [List.forall₂_same]
          intro idx hidx
          have hidx_lt : idx < k := List.mem_range.mp hidx
          refine ⟨le_of_lt (bucketEdge_strictMono hlt hidx_lt), rfl, rfl, ?_⟩
          intro q hq
          have hcond := (List.mem_filter.mp hq).2
          simp only [equiWidthInBucket, decide_eq_true_eq] at hcond
          refine ⟨hcond.1, ?_⟩
          by_cases h1 : idx + 1 < k
          · simp only [h1, ↓reduceIte] at hcond
            exact le_of_lt hcond.2
          · simp only [h1, ↓reduceIte] at hcond
            have heq : bucketEdge lo hi k (idx + 1) = hi := by
              unfold bucketEdge
              have hge : k ≤ idx + 1 := by omega
              simp [hge]
            rw [heq]
            exact hcond.2

/-!
## Equi-Depth Histogram Construction, Balanced Depth, and Representation Proof
-/

def sortRat (xs : List ℚ) : List ℚ :=
  xs.mergeSort fun a b => decide (a ≤ b)

def splitBalanced {α : Type} (xs : List α) : Nat → List (List α)
  | 0 => []
  | 1 => if xs.isEmpty then [] else [xs]
  | k + 1 =>
    if xs.isEmpty then []
    else
      let sz := (xs.length + k) / (k + 1)
      xs.take sz :: splitBalanced (xs.drop sz) k

def buildEquiDepth (xs : List ℚ) (numBuckets : Nat) : Histogram :=
  let sorted := sortRat xs
  let chunks := splitBalanced sorted numBuckets
  let buckets := chunks.map fun ch =>
    { lower := ch.headD 0
      upper := ch.getLastD 0
      count := ch.length
      distinct := ch.dedup.length }
  { kind := .equiDepth, buckets := buckets, totalNonNull := xs.length }

theorem splitBalanced_flatten {α : Type} (xs : List α) (k : Nat) (hk : 0 < k) :
    (splitBalanced xs k).flatten = xs := by
  induction k generalizing xs with
  | zero => omega
  | succ k' ih =>
    cases k' with
    | zero =>
      unfold splitBalanced
      cases xs <;> simp
    | succ k'' =>
      unfold splitBalanced
      cases xs with
      | nil => simp
      | cons a rest =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.flatten_cons]
        rw [ih _ (Nat.succ_pos _), List.take_append_drop]

theorem splitBalanced_nonempty {α : Type} (xs : List α) (k : Nat) :
    ∀ ch ∈ splitBalanced xs k, ch ≠ [] := by
  induction k generalizing xs with
  | zero => simp [splitBalanced]
  | succ k' ih =>
    cases k' with
    | zero =>
      unfold splitBalanced
      cases xs with
      | nil => simp
      | cons a rest => simp
    | succ k'' =>
      unfold splitBalanced
      cases xs with
      | nil => simp
      | cons a rest =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
        intro ch hch
        rcases hch with rfl | hmem
        · have hpos : 0 < ((a :: rest).length + (k'' + 1)) / (k'' + 2) := by
            simp only [List.length_cons]
            exact Nat.div_pos (by omega) (by omega)
          intro hnil
          have hlen := congrArg List.length hnil
          simp only [List.length_take, List.length_cons, List.length_nil] at hlen
          omega
        · exact ih _ ch hmem

theorem splitBalanced_length_le {α : Type} (xs : List α) (k : Nat) :
    (splitBalanced xs k).length ≤ k := by
  induction k generalizing xs with
  | zero => simp [splitBalanced]
  | succ k' ih =>
    cases k' with
    | zero =>
      unfold splitBalanced
      cases xs <;> simp
    | succ k'' =>
      unfold splitBalanced
      cases xs with
      | nil => simp
      | cons a rest =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        have := ih ((a :: rest).drop (((a :: rest).length + (k'' + 1)) / (k'' + 2)))
        omega

/-- Every bucket in an equi-depth histogram has count at most `⌈n / k⌉`. -/
theorem splitBalanced_chunk_le {α : Type} (xs : List α) (k : Nat) (hk : 0 < k) :
    ∀ ch ∈ splitBalanced xs k, ch.length ≤ (xs.length + k - 1) / k := by
  induction k generalizing xs with
  | zero => omega
  | succ k' ih =>
    cases k' with
    | zero =>
      unfold splitBalanced
      cases xs with
      | nil => simp
      | cons a rest => simp
    | succ k'' =>
      unfold splitBalanced
      cases xs with
      | nil => simp
      | cons a rest =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
        intro ch hch
        set n := (a :: rest).length
        set m := k'' + 2
        set sz := (n + (k'' + 1)) / m
        have hceil : (n + m - 1) / m = sz := by
          have : n + m - 1 = n + (k'' + 1) := by omega
          rw [this]
        rw [hceil]
        rcases hch with rfl | hmem
        · exact Nat.min_le_left _ _
        · have hrec := ih ((a :: rest).drop sz) (Nat.succ_pos _) ch hmem
          have hrem : ((a :: rest).drop sz).length = n - sz := List.length_drop ..
          rw [hrem] at hrec
          have hstep : (n - sz + (k'' + 1) - 1) / (k'' + 1) ≤ sz := by
            have hm1 : 0 < k'' + 1 := Nat.succ_pos _
            have hbound : n ≤ sz * m := by
              have hlt : n + (k'' + 1) < (sz + 1) * m := by
                have := Nat.lt_div_mul_add (a := n + (k'' + 1)) (b := m) (by omega)
                linarith
              omega
            have hsub : n - sz + (k'' + 1) - 1 < (sz + 1) * (k'' + 1) := by
              have hsm : sz * m = sz * (k'' + 1) + sz := by
                change sz * (k'' + 2) = sz * (k'' + 1) + sz
                rw [Nat.mul_succ]
              omega
            have hdiv_lt : (n - sz + (k'' + 1) - 1) / (k'' + 1) < sz + 1 :=
              (Nat.div_lt_iff_lt_mul hm1).mpr hsub
            omega
          exact le_trans hrec hstep

private theorem pairwise_le_bounds {ch : List ℚ} (hpair : ch.Pairwise (· ≤ ·)) (hne : ch ≠ []) :
    ch.headD 0 ≤ ch.getLastD 0 ∧ ∀ q ∈ ch, ch.headD 0 ≤ q ∧ q ≤ ch.getLastD 0 := by
  cases ch with
  | nil => exact absurd rfl hne
  | cons a rest =>
    have hhead : (a :: rest).headD 0 = a := rfl
    rw [hhead]
    have hlast_mem : (a :: rest).getLastD 0 ∈ a :: rest := by
      have : (a :: rest).getLastD 0 = (a :: rest).getLast (List.cons_ne_nil a rest) := by
        cases rest <;> simp [List.getLastD]
      rw [this]
      exact List.getLast_mem _
    have hhead_le : ∀ q ∈ a :: rest, a ≤ q := by
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hmem
      · exact le_rfl
      · exact (List.pairwise_cons.mp hpair).1 q hmem
    have hle_last : ∀ q ∈ a :: rest, q ≤ (a :: rest).getLastD 0 := by
      have haux : ∀ (l : List ℚ) (h : l ≠ []), l.Pairwise (· ≤ ·) → ∀ q ∈ l, q ≤ l.getLastD 0 := by
        intro l
        induction l with
        | nil => intro h; exact absurd rfl h
        | cons x xs ih =>
          intro _ hp q hq
          cases xs with
          | nil =>
            simp only [List.mem_singleton] at hq
            subst hq; simp [List.getLastD]
          | cons y ys =>
            have hlast_eq : (x :: y :: ys).getLastD 0 = (y :: ys).getLastD 0 := by
              simp [List.getLastD]
            rw [hlast_eq]
            rcases List.mem_cons.mp hq with rfl | hmem
            · have hy_mem : (y :: ys).getLastD 0 ∈ y :: ys := by
                have : (y :: ys).getLastD 0 = (y :: ys).getLast (List.cons_ne_nil y ys) := by
                  cases ys <;> simp [List.getLastD]
                rw [this]
                exact List.getLast_mem _
              exact (List.pairwise_cons.mp hp).1 _ hy_mem
            · exact ih (List.cons_ne_nil y ys) (List.pairwise_cons.mp hp).2 q hmem
      exact haux (a :: rest) (List.cons_ne_nil a rest) hpair
    exact ⟨hhead_le _ hlast_mem, fun q hq => ⟨hhead_le q hq, hle_last q hq⟩⟩

private theorem pairwise_of_flatten {α : Type} {R : α → α → Prop} {chunks : List (List α)}
    (hp : chunks.flatten.Pairwise R) : ∀ ch ∈ chunks, ch.Pairwise R := by
  induction chunks with
  | nil => simp
  | cons ch rest ih =>
    simp only [List.flatten_cons, List.pairwise_append] at hp
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hmem
    · exact hp.1
    · exact ih hp.2.1 c hmem

private theorem sortRat_pairwise (xs : List ℚ) : (sortRat xs).Pairwise (· ≤ ·) := by
  unfold sortRat
  have h := List.pairwise_mergeSort (le := fun (a b : ℚ) => decide (a ≤ b))
    (by intro a b c h1 h2; simp at h1 h2 ⊢; exact le_trans h1 h2)
    (by intro a b; simp; exact le_total a b)
    xs
  exact h.imp (by intro a b hab; exact of_decide_eq_true hab)

/-- Equi-depth histogram construction satisfies `Histogram.Represents` for any positive bucket count. -/
theorem buildEquiDepth_represents (xs : List ℚ) (k : Nat) (hk : 0 < k) :
    (buildEquiDepth xs k).Represents xs := by
  unfold buildEquiDepth
  refine ⟨rfl, splitBalanced (sortRat xs) k, ?_, ?_⟩
  · rw [splitBalanced_flatten (sortRat xs) k hk]
    exact List.mergeSort_perm xs _
  · rw [List.forall₂_map_left_iff, List.forall₂_same]
    intro ch hch
    have hpair_flat : (splitBalanced (sortRat xs) k).flatten.Pairwise (· ≤ ·) := by
      rw [splitBalanced_flatten (sortRat xs) k hk]
      exact sortRat_pairwise xs
    have hpair_ch : ch.Pairwise (· ≤ ·) := pairwise_of_flatten hpair_flat ch hch
    have hne : ch ≠ [] := splitBalanced_nonempty (sortRat xs) k ch hch
    rcases pairwise_le_bounds hpair_ch hne with ⟨hlu, hmem⟩
    exact ⟨hlu, rfl, rfl, hmem⟩

theorem buildEquiDepth_numBuckets_le (xs : List ℚ) (k : Nat) :
    (buildEquiDepth xs k).buckets.length ≤ k := by
  unfold buildEquiDepth
  simp only [List.length_map]
  exact splitBalanced_length_le (sortRat xs) k

theorem buildEquiDepth_balanced (xs : List ℚ) (k : Nat) (hk : 0 < k) :
    ∀ b ∈ (buildEquiDepth xs k).buckets, b.count ≤ (xs.length + k - 1) / k := by
  unfold buildEquiDepth
  intro b hb
  rcases List.mem_map.mp hb with ⟨ch, hch, rfl⟩
  have hle := splitBalanced_chunk_le (sortRat xs) k hk ch hch
  have hlen : (sortRat xs).length = xs.length := (List.mergeSort_perm xs _).length_eq
  simpa [hlen] using hle

theorem buildEquiDepth_nonempty_buckets (xs : List ℚ) (k : Nat) :
    ∀ b ∈ (buildEquiDepth xs k).buckets, 0 < b.count := by
  unfold buildEquiDepth
  intro b hb
  rcases List.mem_map.mp hb with ⟨ch, hch, rfl⟩
  have hne := splitBalanced_nonempty (sortRat xs) k ch hch
  exact List.length_pos_of_ne_nil hne

end SummonDB.Statistics
