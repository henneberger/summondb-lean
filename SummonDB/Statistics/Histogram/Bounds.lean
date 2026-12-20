import SummonDB.Statistics.Frequency

namespace SummonDB.Statistics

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
  have hmulZ : r.num ≤ (n : Int) * (r.den : Int) := by
    have h := Rat.le_def.mp hle
    change r.num * (1 : Nat) ≤ (n : Int) * (r.den : Int) at h
    simpa only [Nat.cast_one, Int.mul_one] using h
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
  have hcrossZ : r1.num * (r2.den : Int) ≤ r2.num * (r1.den : Int) :=
    Rat.le_def.mp hle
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
  rcases h with ⟨kind, bs, tot⟩
  rcases hr with ⟨htot, chunks, hperm, hrel⟩
  dsimp only at hrel ⊢
  rw [← hperm.length_eq, List.length_flatten]
  clear htot hperm
  induction hrel with
  | nil => simp
  | cons hcov _ ih =>
    simp only [List.map_cons, List.sum_cons, hcov.2.1, ih]

private theorem nodup_subset_sum_dedup {α : Type} [DecidableEq α] (chunks : List (List α)) :
    chunks.flatten.dedup.length ≤ (chunks.map fun ch => ch.dedup.length).sum := by
  induction chunks with
  | nil => simp
  | cons ch rest ih =>
    simp only [List.flatten_cons, List.map_cons, List.sum_cons]
    have hsub : ∀ x ∈ (ch ++ rest.flatten).dedup, x ∈ ch.dedup ++ rest.flatten.dedup := by
      intro x hx
      rw [List.mem_dedup, List.mem_append] at hx
      rw [List.mem_append, List.mem_dedup, List.mem_dedup]
      exact hx
    have hle : (ch ++ rest.flatten).dedup.length ≤ (ch.dedup ++ rest.flatten.dedup).length := by
      have haux : ∀ (xs ys : List α), xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length := by
        intro xs
        induction xs with
        | nil => intro _ _ _; simp
        | cons a tl ihtl =>
          intro ys hnd hmem
          simp only [List.nodup_cons] at hnd
          have ha : a ∈ ys := hmem a (List.mem_cons_self ..)
          have htl : ∀ x ∈ tl, x ∈ ys.erase a := by
            intro x hx
            have hne : x ≠ a := fun h => hnd.1 (h ▸ hx)
            exact (List.mem_erase_of_ne hne).mpr (hmem x (List.mem_cons_of_mem _ hx))
          have hlen := List.length_erase_of_mem ha
          have hpos : 0 < ys.length := List.length_pos_of_mem ha
          have hrec := ihtl (ys.erase a) hnd.2 htl
          simp only [List.length_cons]
          omega
      exact haux _ _ (List.nodup_dedup _) hsub
    rw [List.length_append] at hle
    omega

/-- NDV conservation lower bound: the sum of per-bucket distinct counts is always at least
the true overall NDV (equality holds when buckets are value-disjoint; ties across buckets can
only increase the sum). -/
theorem Histogram.Represents.ndv_le_sum_distinct {h : Histogram} {xs : List ℚ}
    (hr : h.Represents xs) : xs.dedup.length ≤ (h.buckets.map (·.distinct)).sum := by
  rcases h with ⟨kind, bs, tot⟩
  rcases hr with ⟨htot, chunks, hperm, hrel⟩
  dsimp only at hrel ⊢
  have hdedup_eq : chunks.flatten.dedup.length = xs.dedup.length := by
    have hperm_dedup : chunks.flatten.dedup.Perm xs.dedup := by
      rw [List.perm_ext_iff_of_nodup (List.nodup_dedup _) (List.nodup_dedup _)]
      intro q
      rw [List.mem_dedup, List.mem_dedup]
      exact hperm.mem_iff
    exact hperm_dedup.length_eq
  rw [← hdedup_eq]
  have hsum : (bs.map (·.distinct)).sum = (chunks.map fun ch => ch.dedup.length).sum := by
    clear htot hperm hdedup_eq
    induction hrel with
    | nil => simp
    | cons hcov _ ih => simp only [List.map_cons, List.sum_cons, hcov.2.2.1, ih]
  rw [hsum]
  exact nodup_subset_sum_dedup chunks

/-- NDV upper bound: the sum of per-bucket distinct counts never exceeds the total row count. -/
theorem Histogram.Represents.sum_distinct_le_count {h : Histogram} {xs : List ℚ}
    (hr : h.Represents xs) : (h.buckets.map (·.distinct)).sum ≤ xs.length := by
  rw [← hr.sum_counts]
  have hwf := hr.buckets_wf
  rcases h with ⟨kind, bs, tot⟩
  dsimp only at hwf ⊢
  clear hr
  induction bs with
  | nil => simp
  | cons b rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have hb := (hwf b (List.mem_cons_self ..)).2.1
    have hrest := ih (fun x hx => hwf x (List.mem_cons_of_mem _ hx))
    omega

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

private theorem represents_filter_lower_le {h : Histogram} {xs : List ℚ}
    (hr : h.Represents xs) (bp : HistogramBucket → Bool) (qp : ℚ → Bool)
    (himp : ∀ b ch, BucketCovers b ch → bp b = true → ∀ q ∈ ch, qp q = true) :
    ((h.buckets.filter bp).map (·.count)).sum ≤ (xs.filter qp).length := by
  rcases h with ⟨kind, bs, tot⟩
  rcases hr with ⟨htot, chunks, hperm, hrel⟩
  rw [← perm_filter_length _ hperm, flatten_filter_length]
  dsimp only at hrel ⊢
  clear htot hperm
  induction hrel with
  | nil => simp
  | @cons b ch bs cs hcov _ ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    cases hbp : bp b
    · simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [↓reduceIte, List.map_cons, List.sum_cons]
      have hall : ch.filter qp = ch := List.filter_eq_self.mpr (himp b ch hcov hbp)
      rw [hall, hcov.2.1]; omega

private theorem represents_filter_le_upper {h : Histogram} {xs : List ℚ}
    (hr : h.Represents xs) (bp : HistogramBucket → Bool) (qp : ℚ → Bool)
    (himp : ∀ b ch, BucketCovers b ch → bp b = false → ∀ q ∈ ch, qp q = false) :
    (xs.filter qp).length ≤ ((h.buckets.filter bp).map (·.count)).sum := by
  rcases h with ⟨kind, bs, tot⟩
  rcases hr with ⟨htot, chunks, hperm, hrel⟩
  rw [← perm_filter_length _ hperm, flatten_filter_length]
  dsimp only at hrel ⊢
  clear htot hperm
  induction hrel with
  | nil => simp
  | @cons b ch bs cs hcov _ ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    cases hbp : bp b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hnone : ch.filter qp = [] := by
        rw [List.filter_eq_nil_iff]
        intro q hq; simp [himp b ch hcov hbp q hq]
      rw [hnone]; simp [ih]
    · simp only [↓reduceIte, List.map_cons, List.sum_cons]
      have hle : (ch.filter qp).length ≤ ch.length := List.length_filter_le _ _
      rw [hcov.2.1]; omega

theorem Histogram.Represents.rangeGt_lower_le {h : Histogram} {xs : List ℚ}
    (hr : h.Represents xs) (c : ℚ) :
    h.rangeGtLower c ≤ (xs.filter fun q => decide (c < q)).length :=
  represents_filter_lower_le hr _ _ fun _ _ hcov hlt q hq => by
    simp [lt_of_lt_of_le (of_decide_eq_true hlt) (hcov.2.2.2 q hq).1]

theorem Histogram.Represents.rangeGt_le_upper {h : Histogram} {xs : List ℚ}
    (hr : h.Represents xs) (c : ℚ) :
    (xs.filter fun q => decide (c < q)).length ≤ h.rangeGtUpper c :=
  represents_filter_le_upper hr _ _ fun _ _ hcov hlt q hq => by
    simp [not_lt.mpr (le_trans (hcov.2.2.2 q hq).2 (not_lt.mp (of_decide_eq_false hlt)))]

theorem Histogram.Represents.rangeLt_lower_le {h : Histogram} {xs : List ℚ}
    (hr : h.Represents xs) (c : ℚ) :
    h.rangeLtLower c ≤ (xs.filter fun q => decide (q < c)).length :=
  represents_filter_lower_le hr _ _ fun _ _ hcov hlt q hq => by
    simp [lt_of_le_of_lt (hcov.2.2.2 q hq).2 (of_decide_eq_true hlt)]

theorem Histogram.Represents.rangeLt_le_upper {h : Histogram} {xs : List ℚ}
    (hr : h.Represents xs) (c : ℚ) :
    (xs.filter fun q => decide (q < c)).length ≤ h.rangeLtUpper c :=
  represents_filter_le_upper hr _ _ fun _ _ hcov hlt q hq => by
    simp [not_lt.mpr (le_trans (not_lt.mp (of_decide_eq_false hlt)) (hcov.2.2.2 q hq).1)]

theorem Histogram.Represents.eq_lower_le {h : Histogram} {xs : List ℚ}
    (hr : h.Represents xs) (c : ℚ) :
    h.eqLower c ≤ xs.count c := by
  rcases h with ⟨kind, bs, tot⟩
  rcases hr with ⟨htot, chunks, hperm, hrel⟩
  rw [← hperm.count_eq, flatten_count]
  unfold Histogram.eqLower
  dsimp only at hrel ⊢
  clear htot hperm
  induction hrel with
  | nil => simp
  | @cons b ch bs cs hcov _ ih =>
    rcases hcov with ⟨_, hcnt, _, hmem⟩
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    by_cases heq : b.lower = c ∧ b.upper = c
    · have hdec : decide (b.lower = c ∧ b.upper = c) = true := decide_eq_true heq
      simp only [hdec, ↓reduceIte, List.map_cons, List.sum_cons]
      have hall : ch.count c = ch.length := by
        rw [List.count_eq_length]
        intro q hq
        have ⟨h1, h2⟩ := hmem q hq
        rw [heq.1] at h1
        rw [heq.2] at h2
        simp [le_antisymm h2 h1]
      rw [hall, hcnt]
      omega
    · have hdec : decide (b.lower = c ∧ b.upper = c) = false := decide_eq_false heq
      simp only [hdec, Bool.false_eq_true, ↓reduceIte]
      omega

theorem Histogram.Represents.eq_le_upper {h : Histogram} {xs : List ℚ}
    (hr : h.Represents xs) (c : ℚ) :
    xs.count c ≤ h.eqUpper c := by
  rcases h with ⟨kind, bs, tot⟩
  rcases hr with ⟨htot, chunks, hperm, hrel⟩
  rw [← hperm.count_eq, flatten_count]
  unfold Histogram.eqUpper
  dsimp only at hrel ⊢
  clear htot hperm
  induction hrel with
  | nil => simp
  | @cons b ch bs cs hcov _ ih =>
    rcases hcov with ⟨_, hcnt, _, hmem⟩
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    by_cases hin : b.lower ≤ c ∧ c ≤ b.upper
    · have hdec : decide (b.lower ≤ c ∧ c ≤ b.upper) = true := decide_eq_true hin
      simp only [hdec, ↓reduceIte, List.map_cons, List.sum_cons]
      have hle : ch.count c ≤ ch.length := List.count_le_length
      omega
    · have hdec : decide (b.lower ≤ c ∧ c ≤ b.upper) = false := decide_eq_false hin
      simp only [hdec, Bool.false_eq_true, ↓reduceIte]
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

private theorem test_eq_num_row (r : Row) (col : Nat) (c : ℚ) :
    test (.eq (.col col) (.lit (.num c))) r =
      match (Row.atCol r col).number? with
      | some q => decide (q = c)
      | none => false := by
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

private theorem count_numericValues_eq_filter_eq (t : Table) (col : Nat) (c : ℚ) :
    (numericValues t col).count c = (t.filter (test (.eq (.col col) (.lit (.num c))))).length := by
  rw [filter_num_eq_numericValues t col _ (fun q => q == c) (fun r => by
        rw [test_eq_num_row]
        cases (Row.atCol r col).number? with
        | none => rfl
        | some q => by_cases h : q = c <;> simp [h]),
    List.count_eq_countP, List.countP_eq_length_filter]

theorem Histogram.Represents.table_filter_eq_interval {h : Histogram} {t : Table} {col : Nat}
    (hr : h.Represents (numericValues t col)) (c : ℚ) :
    h.eqLower c ≤ (t.filter (test (.eq (.col col) (.lit (.num c))))).length ∧
    (t.filter (test (.eq (.col col) (.lit (.num c))))).length ≤ h.eqUpper c := by
  rw [← count_numericValues_eq_filter_eq]
  exact ⟨hr.eq_lower_le c, hr.eq_le_upper c⟩

end SummonDB.Statistics
