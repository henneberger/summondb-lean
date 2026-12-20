import SummonDB.Statistics.Histogram.Bounds

namespace SummonDB.Statistics

/-!
## Estimator Arithmetic Laws (Interval Membership & Monotonicity)
-/

private theorem ratFloorNat_frac_le {num den : ℚ} {n : Nat}
    (hnum : 0 ≤ num) (hden : 0 < den) (hle : num ≤ den) :
    ratFloorNat ((num / den) * (n : ℚ)) ≤ n := by
  have hfrac_nonneg : (0 : ℚ) ≤ num / den := div_nonneg hnum (le_of_lt hden)
  have hfrac_le_one : num / den ≤ 1 := (div_le_iff₀ hden).mpr (by rw [one_mul]; exact hle)
  have hr_le : (num / den) * (n : ℚ) ≤ (n : ℚ) := by
    calc
      (num / den) * (n : ℚ) ≤ 1 * (n : ℚ) :=
        mul_le_mul_of_nonneg_right hfrac_le_one (Nat.cast_nonneg _)
      _ = (n : ℚ) := one_mul _
  exact ratFloorNat_le_of_le (mul_nonneg hfrac_nonneg (Nat.cast_nonneg _)) hr_le

private theorem ratFloorNat_frac_mono {num1 num2 den : ℚ} {n : Nat}
    (hnum1 : 0 ≤ num1) (hden : 0 < den) (hle : num1 ≤ num2) :
    ratFloorNat ((num1 / den) * (n : ℚ)) ≤ ratFloorNat ((num2 / den) * (n : ℚ)) := by
  have hr1_nonneg : (0 : ℚ) ≤ (num1 / den) * (n : ℚ) :=
    mul_nonneg (div_nonneg hnum1 (le_of_lt hden)) (Nat.cast_nonneg _)
  have hfrac : num1 / den ≤ num2 / den :=
    div_le_div_of_nonneg_right hle (le_of_lt hden)
  exact ratFloorNat_mono hr1_nonneg (mul_le_mul_of_nonneg_right hfrac (Nat.cast_nonneg _))

private theorem sum_estimate_in_interval (bs : List HistogramBucket)
    (est : HistogramBucket → Nat) (loPred hiPred : HistogramBucket → Bool)
    (hlo : ∀ b ∈ bs, loPred b = true → b.count ≤ est b)
    (hhi : ∀ b ∈ bs, est b ≤ if hiPred b then b.count else 0) :
    ((bs.filter loPred).map (·.count)).sum ≤ (bs.map est).sum ∧
    (bs.map est).sum ≤ ((bs.filter hiPred).map (·.count)).sum := by
  induction bs with
  | nil => simp
  | cons b rest ih =>
    have hrest := ih
      (fun x hx => hlo x (List.mem_cons_of_mem _ hx))
      (fun x hx => hhi x (List.mem_cons_of_mem _ hx))
    have h1 := hlo b (List.mem_cons_self ..)
    have h2 := hhi b (List.mem_cons_self ..)
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    constructor
    · cases hlp : loPred b
      · simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · have := h1 hlp
        simp only [↓reduceIte, List.map_cons, List.sum_cons]; omega
    · cases hhp : hiPred b
      · simp only [hhp, Bool.false_eq_true, ↓reduceIte] at h2 ⊢; omega
      · simp only [hhp, ↓reduceIte, List.map_cons, List.sum_cons] at h2 ⊢; omega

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
      exact ratFloorNat_frac_le (sub_nonneg.mpr (le_of_lt hlt))
        (sub_pos.mpr (lt_of_le_of_lt hle hlt)) (sub_le_sub_left hle _)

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
      exact ratFloorNat_frac_le (sub_nonneg.mpr (le_of_lt hlt))
        (sub_pos.mpr (lt_of_lt_of_le hlt hle)) (sub_le_sub_right hle _)

theorem Histogram.estimateGt_in_interval {h : Histogram}
    (hwf : ∀ b ∈ h.buckets, b.lower ≤ b.upper) (c : ℚ) :
    h.rangeGtLower c ≤ h.estimateGt c ∧ h.estimateGt c ≤ h.rangeGtUpper c :=
  sum_estimate_in_interval h.buckets (·.estimateGt c)
    (fun b => decide (c < b.lower)) (fun b => decide (c < b.upper))
    (fun b _ h1 => by simp [HistogramBucket.estimateGt, of_decide_eq_true h1])
    (fun b hb => by
      by_cases h2 : c < b.upper
      · simp [h2, HistogramBucket.estimateGt_le_count]
      · have h1 : ¬ c < b.lower := not_lt.mpr (le_trans (hwf b hb) (not_lt.mp h2))
        simp [HistogramBucket.estimateGt, h1, h2, not_lt.mp h2])

theorem Histogram.estimateLt_in_interval {h : Histogram}
    (hwf : ∀ b ∈ h.buckets, b.lower ≤ b.upper) (c : ℚ) :
    h.rangeLtLower c ≤ h.estimateLt c ∧ h.estimateLt c ≤ h.rangeLtUpper c :=
  sum_estimate_in_interval h.buckets (·.estimateLt c)
    (fun b => decide (b.upper < c)) (fun b => decide (b.lower < c))
    (fun b _ h1 => by simp [HistogramBucket.estimateLt, of_decide_eq_true h1])
    (fun b hb => by
      by_cases h2 : b.lower < c
      · simp [h2, HistogramBucket.estimateLt_le_count]
      · have h1 : ¬ b.upper < c := not_lt.mpr (le_trans (not_lt.mp h2) (hwf b hb))
        simp [HistogramBucket.estimateLt, h1, h2, not_lt.mp h2])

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
    h.eqLower c ≤ h.estimateEq c ∧ h.estimateEq c ≤ h.eqUpper c :=
  sum_estimate_in_interval h.buckets (·.estimateEq c)
    (fun b => decide (b.lower = c ∧ b.upper = c)) (fun b => decide (b.lower ≤ c ∧ c ≤ b.upper))
    (fun b _ h1 => by simpa [of_decide_eq_true h1] using (HistogramBucket.estimateEq_bounds b c).1)
    (fun b _ => by simpa [decide_eq_true_eq] using (HistogramBucket.estimateEq_bounds b c).2)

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
      exact ratFloorNat_frac_mono (sub_nonneg.mpr (le_of_lt (not_le.mp h2)))
        (sub_pos.mpr (lt_of_le_of_lt (not_lt.mp h1) (lt_of_le_of_lt hle (not_le.mp h2))))
        (sub_le_sub_left hle _)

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
      exact ratFloorNat_frac_mono (sub_nonneg.mpr (le_of_lt (not_le.mp h1)))
        (sub_pos.mpr (lt_of_lt_of_le (not_le.mp h1) (le_trans hle (not_lt.mp h2))))
        (sub_le_sub_right hle _)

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
