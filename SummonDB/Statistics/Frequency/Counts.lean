import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Perm.Basic
import SummonDB.Semantics.Aggregates
import SummonDB.Semantics.Joins
import SummonDB.Semantics.Predicates
import SummonDB.Statistics.Distributions

namespace SummonDB.Statistics

section GenericFrequency

variable {α : Type}

def freqSum (fs : List (α × Nat)) : Nat :=
  (fs.map Prod.snd).sum

def maxFreq (fs : List (α × Nat)) : Nat :=
  fs.foldr (fun p acc => max p.2 acc) 0

def sumSqFreq (fs : List (α × Nat)) : Nat :=
  (fs.map fun p => p.2 * p.2).sum

def mcvList (fs : List (α × Nat)) (k : Nat) : List (α × Nat) :=
  (fs.mergeSort fun a b => decide (b.2 ≤ a.2)).take k

def heavyHitters (fs : List (α × Nat)) (thresholdBp : Nat) : List (α × Nat) :=
  let total := freqSum fs
  fs.filter fun p => decide (thresholdBp * total ≤ p.2 * 10000)

/-- Skew amplification factor in basis points: `10000 * NDV * ∑ fᵢ² / (∑ fᵢ)²`.
Equals `10000` for perfectly uniform distributions and is always `≥ 10000` when non-empty. -/
def skewFactorBp (fs : List (α × Nat)) : Nat :=
  let s := freqSum fs
  if s = 0 then 0 else (fs.length * sumSqFreq fs * 10000) / (s * s)

/-- Maximum single-key share in basis points (`0..10000`). -/
def topKeyShareBp (fs : List (α × Nat)) : Nat :=
  let s := freqSum fs
  if s = 0 then 0 else (maxFreq fs * 10000) / s

section WithDecEq

variable [DecidableEq α]

def insertFreq (x : α) : List (α × Nat) → List (α × Nat)
  | [] => [(x, 1)]
  | (k, c) :: rest => if k = x then (k, c + 1) :: rest else (k, c) :: insertFreq x rest

def freqLookup : List (α × Nat) → α → Nat
  | [], _ => 0
  | (k, c) :: rest, x => if k = x then c else freqLookup rest x

def buildFreqTable (xs : List α) : List (α × Nat) :=
  xs.foldr insertFreq []

def freqInnerProduct (fs1 fs2 : List (α × Nat)) : Nat :=
  (fs1.map fun p => p.2 * freqLookup fs2 p.1).sum

def freqSemiCount (fs1 fs2 : List (α × Nat)) : Nat :=
  ((fs1.filter fun p => 0 < freqLookup fs2 p.1).map Prod.snd).sum

theorem freqLookup_insertFreq_same (x : α) (fs : List (α × Nat)) :
    freqLookup (insertFreq x fs) x = freqLookup fs x + 1 := by
  induction fs with
  | nil => simp [insertFreq, freqLookup]
  | cons p rest ih =>
    rcases p with ⟨k, c⟩
    by_cases h : k = x
    · simp [insertFreq, freqLookup, h]
    · simp [insertFreq, freqLookup, h, ih]

theorem freqLookup_insertFreq_ne (x y : α) (hxy : x ≠ y) (fs : List (α × Nat)) :
    freqLookup (insertFreq x fs) y = freqLookup fs y := by
  induction fs with
  | nil => simp [insertFreq, freqLookup, hxy]
  | cons p rest ih =>
    rcases p with ⟨k, c⟩
    by_cases hkx : k = x
    · subst hkx
      simp [insertFreq, freqLookup, hxy]
    · by_cases hky : k = y
      · subst hky
        simp [insertFreq, freqLookup, hkx]
      · simp [insertFreq, freqLookup, hkx, hky, ih]

theorem freqLookup_buildFreqTable (xs : List α) (x : α) :
    freqLookup (buildFreqTable xs) x = xs.count x := by
  induction xs with
  | nil => simp [buildFreqTable, freqLookup]
  | cons a rest ih =>
    change freqLookup (insertFreq a (buildFreqTable rest)) x = (a :: rest).count x
    by_cases h : a = x
    · subst h
      rw [freqLookup_insertFreq_same, ih, List.count_cons_self]
    · rw [freqLookup_insertFreq_ne a x h, ih]
      simp [List.count_cons, beq_iff_eq, h]

theorem mem_keys_insertFreq (x y : α) (fs : List (α × Nat)) :
    y ∈ (insertFreq x fs).map Prod.fst ↔ y = x ∨ y ∈ fs.map Prod.fst := by
  induction fs with
  | nil => simp [insertFreq]
  | cons p rest ih =>
    rcases p with ⟨k, c⟩
    by_cases h : k = x
    · subst h
      simp [insertFreq]
    · simp only [insertFreq, h, ↓reduceIte, List.map_cons, List.mem_cons, ih]
      exact Iff.intro
        (fun hm => match hm with
          | .inl hk => .inr (.inl hk)
          | .inr (.inl hx) => .inl hx
          | .inr (.inr hr) => .inr (.inr hr))
        (fun hm => match hm with
          | .inl hx => .inr (.inl hx)
          | .inr (.inl hk) => .inl hk
          | .inr (.inr hr) => .inr (.inr hr))

theorem mem_keys_buildFreqTable (xs : List α) (y : α) :
    y ∈ (buildFreqTable xs).map Prod.fst ↔ y ∈ xs := by
  induction xs with
  | nil => simp [buildFreqTable]
  | cons a rest ih =>
    change y ∈ (insertFreq a (buildFreqTable rest)).map Prod.fst ↔ y ∈ a :: rest
    rw [mem_keys_insertFreq, ih, List.mem_cons]

theorem insertFreq_nodup_keys (x : α) (fs : List (α × Nat))
    (h : (fs.map Prod.fst).Nodup) : ((insertFreq x fs).map Prod.fst).Nodup := by
  induction fs with
  | nil => simp [insertFreq]
  | cons p rest ih =>
    rcases p with ⟨k, c⟩
    simp only [List.map_cons, List.nodup_cons] at h
    by_cases hkx : k = x
    · subst hkx
      simp only [insertFreq, ↓reduceIte, List.map_cons, List.nodup_cons]
      exact h
    · simp only [insertFreq, hkx, ↓reduceIte, List.map_cons, List.nodup_cons]
      refine ⟨?_, ih h.2⟩
      rw [mem_keys_insertFreq]
      rintro (rfl | hmem)
      · exact hkx rfl
      · exact h.1 hmem

theorem buildFreqTable_nodup_keys (xs : List α) :
    ((buildFreqTable xs).map Prod.fst).Nodup := by
  induction xs with
  | nil => simp [buildFreqTable]
  | cons a rest ih => exact insertFreq_nodup_keys a (buildFreqTable rest) ih

theorem insertFreq_pos (x : α) (fs : List (α × Nat))
    (h : ∀ p ∈ fs, 0 < p.2) : ∀ p ∈ insertFreq x fs, 0 < p.2 := by
  induction fs with
  | nil =>
    intro p hp
    simp [insertFreq] at hp
    rcases hp with rfl
    omega
  | cons q rest ih =>
    rcases q with ⟨k, c⟩
    intro p hp
    by_cases hkx : k = x
    · simp [insertFreq, hkx] at hp
      rcases hp with rfl | hmem
      · omega
      · exact h p (List.mem_cons_of_mem _ hmem)
    · simp [insertFreq, hkx] at hp
      rcases hp with rfl | hmem
      · exact h (k, c) (List.mem_cons_self ..)
      · exact ih (fun r hr => h r (List.mem_cons_of_mem _ hr)) p hmem

theorem buildFreqTable_pos (xs : List α) :
    ∀ p ∈ buildFreqTable xs, 0 < p.2 := by
  induction xs with
  | nil => simp [buildFreqTable]
  | cons a rest ih => exact insertFreq_pos a (buildFreqTable rest) ih

theorem freqSum_insertFreq (x : α) (fs : List (α × Nat)) :
    freqSum (insertFreq x fs) = freqSum fs + 1 := by
  induction fs with
  | nil => simp [insertFreq, freqSum]
  | cons p rest ih =>
    rcases p with ⟨k, c⟩
    by_cases hkx : k = x
    · simp [insertFreq, freqSum, hkx]
      omega
    · simp [insertFreq, freqSum, hkx]
      have h' : (List.map Prod.snd (insertFreq x rest)).sum = (List.map Prod.snd rest).sum + 1 := ih
      omega

theorem freqSum_buildFreqTable (xs : List α) :
    freqSum (buildFreqTable xs) = xs.length := by
  induction xs with
  | nil => simp [buildFreqTable, freqSum]
  | cons a rest ih =>
    change freqSum (insertFreq a (buildFreqTable rest)) = rest.length + 1
    rw [freqSum_insertFreq, ih]

theorem freqLookup_of_mem_nodup {fs : List (α × Nat)} (hnd : (fs.map Prod.fst).Nodup)
    {p : α × Nat} (hp : p ∈ fs) : freqLookup fs p.1 = p.2 := by
  induction fs with
  | nil => cases hp
  | cons q rest ih =>
    rcases q with ⟨k, c⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hp with rfl | hmem
    · simp [freqLookup]
    · have hne : k ≠ p.1 := by
        intro heq
        apply hnd.1
        rw [heq]
        exact List.mem_map.mpr ⟨p, hmem, rfl⟩
      simp [freqLookup, hne]
      exact ih hnd.2 hmem

theorem freqLookup_le_maxFreq (fs : List (α × Nat)) (x : α) :
    freqLookup fs x ≤ maxFreq fs := by
  induction fs with
  | nil => simp [freqLookup, maxFreq]
  | cons p rest ih =>
    rcases p with ⟨k, c⟩
    by_cases h : k = x
    · simp [freqLookup, maxFreq, h]; omega
    · simp only [freqLookup, h, ↓reduceIte, maxFreq, List.foldr_cons]
      exact le_trans ih (le_max_right _ _)

end WithDecEq

theorem mem_le_maxFreq {fs : List (α × Nat)} {p : α × Nat} (hp : p ∈ fs) :
    p.2 ≤ maxFreq fs := by
  induction fs with
  | nil => cases hp
  | cons q rest ih =>
    rcases List.mem_cons.mp hp with rfl | hmem
    · simp [maxFreq]; omega
    · exact le_trans (ih hmem) (le_max_right _ _)

theorem maxFreq_le_freqSum (fs : List (α × Nat)) :
    maxFreq fs ≤ freqSum fs := by
  induction fs with
  | nil => simp [maxFreq, freqSum]
  | cons p rest ih =>
    simp only [maxFreq, freqSum, List.foldr_cons, List.map_cons, List.sum_cons]
    have : maxFreq rest ≤ freqSum rest := ih
    unfold maxFreq freqSum at this
    omega

theorem length_le_freqSum_of_pos {fs : List (α × Nat)} (hpos : ∀ p ∈ fs, 0 < p.2) :
    fs.length ≤ freqSum fs := by
  induction fs with
  | nil => simp [freqSum]
  | cons p rest ih =>
    have hp : 0 < p.2 := hpos p (List.mem_cons_self ..)
    have hr := ih (fun q hq => hpos q (List.mem_cons_of_mem _ hq))
    simp only [freqSum, List.length_cons, List.map_cons, List.sum_cons] at *
    omega

theorem freqSum_le_length_mul_maxFreq (fs : List (α × Nat)) :
    freqSum fs ≤ fs.length * maxFreq fs := by
  induction fs with
  | nil => simp [freqSum, maxFreq]
  | cons p rest ih =>
    simp only [freqSum, maxFreq, List.length_cons, List.map_cons, List.sum_cons, List.foldr_cons]
    have h1 : p.2 ≤ max p.2 (maxFreq rest) := le_max_left _ _
    have h2 : rest.length * maxFreq rest ≤ rest.length * max p.2 (maxFreq rest) :=
      Nat.mul_le_mul_left _ (le_max_right _ _)
    have h3 : freqSum rest ≤ rest.length * maxFreq rest := ih
    unfold maxFreq at h1 h2 h3
    unfold freqSum at h3
    rw [Nat.add_mul, Nat.one_mul]
    omega

theorem freqSum_le_sumSqFreq (fs : List (α × Nat)) :
    freqSum fs ≤ sumSqFreq fs := by
  induction fs with
  | nil => simp [freqSum, sumSqFreq]
  | cons p rest ih =>
    simp only [freqSum, sumSqFreq, List.map_cons, List.sum_cons]
    have hsq : p.2 ≤ p.2 * p.2 := Nat.le_mul_self p.2
    unfold freqSum sumSqFreq at ih
    omega

theorem sumSqFreq_le_freqSum_mul_maxFreq (fs : List (α × Nat)) :
    sumSqFreq fs ≤ freqSum fs * maxFreq fs := by
  induction fs with
  | nil => simp [sumSqFreq, freqSum, maxFreq]
  | cons p rest ih =>
    simp only [sumSqFreq, freqSum, maxFreq, List.map_cons, List.sum_cons, List.foldr_cons]
    have h1 : p.2 * p.2 ≤ p.2 * max p.2 (maxFreq rest) :=
      Nat.mul_le_mul_left _ (le_max_left _ _)
    have h2 : freqSum rest * maxFreq rest ≤ freqSum rest * max p.2 (maxFreq rest) :=
      Nat.mul_le_mul_left _ (le_max_right _ _)
    have h3 : sumSqFreq rest ≤ freqSum rest * maxFreq rest := ih
    unfold maxFreq at h1 h2 h3
    unfold freqSum at h2 h3
    unfold sumSqFreq at h3
    rw [Nat.add_mul]
    omega

theorem sumSqFreq_le_sq_freqSum (fs : List (α × Nat)) :
    sumSqFreq fs ≤ freqSum fs * freqSum fs :=
  le_trans (sumSqFreq_le_freqSum_mul_maxFreq fs) (Nat.mul_le_mul_left _ (maxFreq_le_freqSum fs))

private theorem nat_add_sq (a b : Nat) : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm b a, Nat.two_mul]
  omega

private theorem two_mul_le_sq_add_sq (a b : Nat) : 2 * (a * b) ≤ a * a + b * b := by
  rcases Nat.le_total a b with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [nat_add_sq a d, Nat.mul_add]
    omega
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [nat_add_sq b d, Nat.add_mul, Nat.mul_comm d b]
    omega

/-- Cauchy-Schwarz / Jensen skew lower bound: `(∑ fᵢ)² ≤ NDV * (∑ fᵢ²)`.
Self-join inner-equijoin cardinality is always at least the uniform estimate `N² / NDV`. -/
theorem sq_freqSum_le_length_mul_sumSqFreq (fs : List (α × Nat)) :
    freqSum fs * freqSum fs ≤ fs.length * sumSqFreq fs := by
  induction fs with
  | nil => simp only [freqSum, sumSqFreq, List.map_nil, List.sum_nil, List.length_nil, Nat.mul_zero, le_refl]
  | cons p rest ih =>
    simp only [freqSum, sumSqFreq, List.length_cons, List.map_cons, List.sum_cons] at *
    set c := p.2
    set S := (rest.map Prod.snd).sum
    set Q := (rest.map fun q => q.2 * q.2).sum
    set m := rest.length
    rcases Nat.eq_zero_or_pos m with hm | hm
    · have hrest : rest = [] := List.eq_nil_of_length_eq_zero hm
      subst hrest
      simp only [List.map_nil, List.sum_nil, List.length_nil, S, Q, m, Nat.add_zero, Nat.zero_add,
        Nat.one_mul, le_refl]
    · have hmul : m * ((c + S) * (c + S)) ≤ m * ((m + 1) * (c * c + Q)) := by
        have hih : S * S ≤ m * Q := ih
        have ham : 2 * (m * c * S) ≤ (m * c) * (m * c) + S * S := two_mul_le_sq_add_sq (m * c) S
        have hm_ih : m * (S * S) ≤ m * (m * Q) := Nat.mul_le_mul_left m hih
        have hlhs : m * ((c + S) * (c + S)) =
            m * (c * c) + 2 * (m * c * S) + m * (S * S) := by
          rw [nat_add_sq c S, Nat.mul_add, Nat.mul_add]
          have h2 : m * (2 * (c * S)) = 2 * (m * c * S) := by
            rw [Nat.mul_left_comm m 2 (c * S), ← Nat.mul_assoc m c S]
          omega
        have hrhs : m * ((m + 1) * (c * c + Q)) =
            m * (c * c) + (m * c) * (m * c) + m * Q + m * (m * Q) := by
          have hmc : (m * c) * (m * c) = m * (m * (c * c)) := by
            rw [Nat.mul_assoc m c (m * c), Nat.mul_left_comm c m c]
          rw [hmc, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add]
          omega
        omega
      exact Nat.le_of_mul_le_mul_left hmul hm

theorem skewFactorBp_ge_uniform {fs : List (α × Nat)} (hs : 0 < freqSum fs) :
    10000 ≤ skewFactorBp fs := by
  have hne : freqSum fs ≠ 0 := Nat.ne_of_gt hs
  unfold skewFactorBp
  simp only [hne, ↓reduceIte]
  have hpos : 0 < freqSum fs * freqSum fs := Nat.mul_pos hs hs
  rw [Nat.le_div_iff_mul_le hpos]
  have hcs := sq_freqSum_le_length_mul_sumSqFreq fs
  calc
    10000 * (freqSum fs * freqSum fs)
      = (freqSum fs * freqSum fs) * 10000 := Nat.mul_comm _ _
    _ ≤ (fs.length * sumSqFreq fs) * 10000 := Nat.mul_le_mul_right _ hcs

theorem topKeyShareBp_le_10000 (fs : List (α × Nat)) :
    topKeyShareBp fs ≤ 10000 := by
  unfold topKeyShareBp
  dsimp only
  by_cases h0 : freqSum fs = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    have hs : 0 < freqSum fs := Nat.pos_of_ne_zero h0
    rw [Nat.div_le_iff_le_mul_add_pred hs]
    have hm := maxFreq_le_freqSum fs
    have hmul : maxFreq fs * 10000 ≤ freqSum fs * 10000 := Nat.mul_le_mul_right _ hm
    have : freqSum fs * 10000 = 10000 * freqSum fs := Nat.mul_comm _ _
    omega

theorem mcvList_length_le (fs : List (α × Nat)) (k : Nat) :
    (mcvList fs k).length ≤ min k fs.length := by
  unfold mcvList
  rw [List.length_take, List.length_mergeSort]

section WithDecEq2

variable [DecidableEq α]

theorem buildFreqTable_length_eq_dedup (xs : List α) :
    (buildFreqTable xs).length = xs.dedup.length := by
  have h1 : (buildFreqTable xs).length = ((buildFreqTable xs).map Prod.fst).length := by simp
  rw [h1]
  have hnodup1 : ((buildFreqTable xs).map Prod.fst).Nodup := buildFreqTable_nodup_keys xs
  have hnodup2 : xs.dedup.Nodup := List.nodup_dedup xs
  have hperm : ((buildFreqTable xs).map Prod.fst).Perm xs.dedup := by
    rw [List.perm_ext_iff_of_nodup hnodup1 hnodup2]
    intro y
    rw [mem_keys_buildFreqTable, List.mem_dedup]
  exact hperm.length_eq

theorem freqInnerProduct_self {fs : List (α × Nat)} (hnd : (fs.map Prod.fst).Nodup) :
    freqInnerProduct fs fs = sumSqFreq fs := by
  unfold freqInnerProduct sumSqFreq
  congr 1
  apply List.map_congr_left
  intro p hp
  rw [freqLookup_of_mem_nodup hnd hp]

theorem freqInnerProduct_le_mul_maxFreq (fs1 fs2 : List (α × Nat)) :
    freqInnerProduct fs1 fs2 ≤ freqSum fs1 * maxFreq fs2 := by
  induction fs1 with
  | nil => simp [freqInnerProduct, freqSum]
  | cons p rest ih =>
    simp only [freqInnerProduct, freqSum, List.map_cons, List.sum_cons]
    have h1 : p.2 * freqLookup fs2 p.1 ≤ p.2 * maxFreq fs2 :=
      Nat.mul_le_mul_left _ (freqLookup_le_maxFreq fs2 p.1)
    unfold freqInnerProduct freqSum at ih
    rw [Nat.add_mul]
    omega

theorem freqInnerProduct_le_prod (fs1 fs2 : List (α × Nat)) :
    freqInnerProduct fs1 fs2 ≤ freqSum fs1 * freqSum fs2 :=
  le_trans (freqInnerProduct_le_mul_maxFreq fs1 fs2) (Nat.mul_le_mul_left _ (maxFreq_le_freqSum fs2))

theorem freqInnerProduct_disjoint {fs1 fs2 : List (α × Nat)}
    (hdisj : ∀ p ∈ fs1, freqLookup fs2 p.1 = 0) :
    freqInnerProduct fs1 fs2 = 0 := by
  induction fs1 with
  | nil => simp [freqInnerProduct]
  | cons p rest ih =>
    simp only [freqInnerProduct, List.map_cons, List.sum_cons]
    rw [hdisj p (List.mem_cons_self ..), Nat.mul_zero, Nat.zero_add]
    exact ih (fun q hq => hdisj q (List.mem_cons_of_mem _ hq))

theorem freqSemiCount_le_freqSum (fs1 fs2 : List (α × Nat)) :
    freqSemiCount fs1 fs2 ≤ freqSum fs1 := by
  induction fs1 with
  | nil => simp [freqSemiCount, freqSum]
  | cons p rest ih =>
    simp only [freqSemiCount, freqSum, List.filter_cons, List.map_cons, List.sum_cons]
    unfold freqSemiCount freqSum at ih
    by_cases h : 0 < freqLookup fs2 p.1
    · simp only [decide_eq_true_eq, h, ↓reduceIte, List.map_cons, List.sum_cons]; omega
    · simp only [decide_eq_true_eq, h, ↓reduceIte]; omega

theorem freqSemiCount_le_innerProduct (fs1 fs2 : List (α × Nat)) :
    freqSemiCount fs1 fs2 ≤ freqInnerProduct fs1 fs2 := by
  induction fs1 with
  | nil => simp [freqSemiCount, freqInnerProduct]
  | cons p rest ih =>
    simp only [freqSemiCount, freqInnerProduct, List.filter_cons, List.map_cons, List.sum_cons]
    unfold freqSemiCount freqInnerProduct at ih
    by_cases h : 0 < freqLookup fs2 p.1
    · simp only [decide_eq_true_eq, h, ↓reduceIte, List.map_cons, List.sum_cons]
      have hmul : p.2 ≤ p.2 * freqLookup fs2 p.1 := Nat.le_mul_of_pos_right p.2 h
      omega
    · simp only [decide_eq_true_eq, h, ↓reduceIte]
      omega

/-- Weighted sum over a frequency table equals summing over the raw list. -/
theorem sum_map_eq_sum_buildFreqTable (xs : List α) (w : α → Nat) :
    (xs.map w).sum = ((buildFreqTable xs).map fun p => p.2 * w p.1).sum := by
  induction xs with
  | nil => simp [buildFreqTable]
  | cons a rest ih =>
    change w a + (rest.map w).sum = ((insertFreq a (buildFreqTable rest)).map fun p => p.2 * w p.1).sum
    rw [ih]
    suffices ∀ fs : List (α × Nat),
        w a + (fs.map fun p => p.2 * w p.1).sum =
        ((insertFreq a fs).map fun p => p.2 * w p.1).sum by
      exact this (buildFreqTable rest)
    intro fs
    induction fs with
    | nil => simp [insertFreq]
    | cons p rest' ih' =>
      rcases p with ⟨k, c⟩
      by_cases h : k = a
      · subst h
        simp [insertFreq, Nat.add_mul]
        omega
      · simp [insertFreq, h]
        omega

end WithDecEq2

end GenericFrequency

end SummonDB.Statistics
