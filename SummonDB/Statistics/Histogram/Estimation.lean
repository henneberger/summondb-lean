import SummonDB.Statistics.Histogram.Bounds

namespace SummonDB.Statistics

/-!
## Estimator Arithmetic Laws (Interval Membership & Monotonicity)
-/

theorem HistogramBucket.estimateGt_le_count (b : HistogramBucket) (c : ℚ) :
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
      have hfrac_le_one : (b.upper - c) / (b.upper - b.lower) ≤ 1 :=
        (div_le_iff₀ hden).mpr (by linarith)
      have hr_nonneg : (0 : ℚ) ≤ ((b.upper - c) / (b.upper - b.lower)) * (b.count : ℚ) :=
        mul_nonneg hfrac_nonneg (Nat.cast_nonneg _)
      have hr_le : ((b.upper - c) / (b.upper - b.lower)) * (b.count : ℚ) ≤ (b.count : ℚ) := by
        calc
          ((b.upper - c) / (b.upper - b.lower)) * (b.count : ℚ)
            ≤ 1 * (b.count : ℚ) := mul_le_mul_of_nonneg_right hfrac_le_one (Nat.cast_nonneg _)
          _ = (b.count : ℚ) := one_mul _
      exact ratFloorNat_le_of_le hr_nonneg hr_le

theorem HistogramBucket.estimateLt_le_count (b : HistogramBucket) (c : ℚ) :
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
      have hfrac_le_one : (c - b.lower) / (b.upper - b.lower) ≤ 1 :=
        (div_le_iff₀ hden).mpr (by linarith)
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
  rcases h with ⟨kind, bs, tot⟩
  simp only [Histogram.rangeGtLower, Histogram.rangeGtUpper, Histogram.estimateGt] at hwf ⊢
  induction bs with
  | nil => simp
  | cons b rest ih =>
    have hb : b.lower ≤ b.upper := hwf b (List.mem_cons_self ..)
    have hrest := ih (fun x hx => hwf x (List.mem_cons_of_mem _ hx))
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    have hle_cnt := HistogramBucket.estimateGt_le_count b c
    constructor
    · by_cases h1 : c < b.lower
      · have hhead : b.estimateGt c = b.count := by simp [HistogramBucket.estimateGt, h1]
        simp only [decide_eq_true_eq, h1, ↓reduceIte, List.map_cons, List.sum_cons, hhead]
        omega
      · simp only [decide_eq_true_eq, h1, ↓reduceIte]; omega
    · by_cases h2 : c < b.upper
      · simp only [decide_eq_true_eq, h2, ↓reduceIte, List.map_cons, List.sum_cons]
        omega
      · have hzero : b.estimateGt c = 0 := by
          unfold HistogramBucket.estimateGt
          have h1 : ¬ c < b.lower := not_lt.mpr (le_trans hb (not_lt.mp h2))
          simp [h1, not_lt.mp h2]
        simp only [decide_eq_true_eq, h2, ↓reduceIte, hzero]; omega

theorem Histogram.estimateLt_in_interval {h : Histogram}
    (hwf : ∀ b ∈ h.buckets, b.lower ≤ b.upper) (c : ℚ) :
    h.rangeLtLower c ≤ h.estimateLt c ∧ h.estimateLt c ≤ h.rangeLtUpper c := by
  rcases h with ⟨kind, bs, tot⟩
  simp only [Histogram.rangeLtLower, Histogram.rangeLtUpper, Histogram.estimateLt] at hwf ⊢
  induction bs with
  | nil => simp
  | cons b rest ih =>
    have hb : b.lower ≤ b.upper := hwf b (List.mem_cons_self ..)
    have hrest := ih (fun x hx => hwf x (List.mem_cons_of_mem _ hx))
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    have hle_cnt := HistogramBucket.estimateLt_le_count b c
    constructor
    · by_cases h1 : b.upper < c
      · have hhead : b.estimateLt c = b.count := by simp [HistogramBucket.estimateLt, h1]
        simp only [decide_eq_true_eq, h1, ↓reduceIte, List.map_cons, List.sum_cons, hhead]
        omega
      · simp only [decide_eq_true_eq, h1, ↓reduceIte]; omega
    · by_cases h2 : b.lower < c
      · simp only [decide_eq_true_eq, h2, ↓reduceIte, List.map_cons, List.sum_cons]
        omega
      · have hzero : b.estimateLt c = 0 := by
          unfold HistogramBucket.estimateLt
          have h1 : ¬ b.upper < c := not_lt.mpr (le_trans (not_lt.mp h2) hb)
          simp [h1, not_lt.mp h2]
        simp only [decide_eq_true_eq, h2, ↓reduceIte, hzero]; omega

private theorem HistogramBucket.estimateEq_bounds (b : HistogramBucket) (c : ℚ) :
    (if b.lower = c ∧ b.upper = c then b.count else 0) ≤ b.estimateEq c ∧
    b.estimateEq c ≤ (if b.lower ≤ c ∧ c ≤ b.upper then b.count else 0) := by
  unfold HistogramBucket.estimateEq
  by_cases heq : b.lower = c ∧ b.upper = c
  · have hin : b.lower ≤ c ∧ c ≤ b.upper := ⟨le_of_eq heq.1, le_of_eq heq.2.symm⟩
    simp [heq, hin]
  · by_cases hin : b.lower ≤ c ∧ c ≤ b.upper
    · simp only [heq, hin, ↓reduceIte, Nat.zero_le, true_and]
      split
      · exact Nat.zero_le _
      · exact Nat.div_le_self _ _
    · simp [heq, hin]

theorem Histogram.estimateEq_in_interval (h : Histogram) (c : ℚ) :
    h.eqLower c ≤ h.estimateEq c ∧ h.estimateEq c ≤ h.eqUpper c := by
  rcases h with ⟨kind, bs, tot⟩
  simp only [Histogram.eqLower, Histogram.eqUpper, Histogram.estimateEq]
  induction bs with
  | nil => simp
  | cons b rest ih =>
    have hb := HistogramBucket.estimateEq_bounds b c
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    by_cases heq : b.lower = c ∧ b.upper = c
    · have hin : b.lower ≤ c ∧ c ≤ b.upper := ⟨le_of_eq heq.1, le_of_eq heq.2.symm⟩
      have h1 : decide (b.lower = c ∧ b.upper = c) = true := decide_eq_true heq
      have h2 : decide (b.lower ≤ c ∧ c ≤ b.upper) = true := decide_eq_true hin
      simp only [h1, h2, ↓reduceIte, List.map_cons, List.sum_cons]
      have hb1 : b.count ≤ b.estimateEq c := by simpa [heq] using hb.1
      have hb2 : b.estimateEq c ≤ b.count := by simpa [hin] using hb.2
      omega
    · by_cases hin : b.lower ≤ c ∧ c ≤ b.upper
      · have h1 : decide (b.lower = c ∧ b.upper = c) = false := decide_eq_false heq
        have h2 : decide (b.lower ≤ c ∧ c ≤ b.upper) = true := decide_eq_true hin
        simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
        have hb2 : b.estimateEq c ≤ b.count := by simpa [hin] using hb.2
        omega
      · have h1 : decide (b.lower = c ∧ b.upper = c) = false := decide_eq_false heq
        have h2 : decide (b.lower ≤ c ∧ c ≤ b.upper) = false := decide_eq_false hin
        simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
        have hb2 : b.estimateEq c ≤ 0 := by simpa [hin] using hb.2
        omega

theorem HistogramBucket.estimateGt_anti {b : HistogramBucket} (hlu : b.lower ≤ b.upper)
    {c1 c2 : ℚ} (hle : c1 ≤ c2) : b.estimateGt c2 ≤ b.estimateGt c1 := by
  unfold HistogramBucket.estimateGt
  by_cases h1 : c1 < b.lower
  · simp only [h1, ↓reduceIte]
    exact HistogramBucket.estimateGt_le_count b c2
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
  rcases h with ⟨kind, bs, tot⟩
  simp only [Histogram.estimateGt] at hwf ⊢
  induction bs with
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
    exact HistogramBucket.estimateLt_le_count b c1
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
  rcases h with ⟨kind, bs, tot⟩
  simp only [Histogram.estimateLt] at hwf ⊢
  induction bs with
  | nil => simp
  | cons b rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := HistogramBucket.estimateLt_mono (hwf b (List.mem_cons_self ..)) hle
    have h2 := ih (fun x hx => hwf x (List.mem_cons_of_mem _ hx))
    omega

end SummonDB.Statistics
