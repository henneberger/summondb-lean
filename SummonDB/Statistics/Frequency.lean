import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith
import SummonDB.Semantics.Aggregates
import SummonDB.Semantics.Joins
import SummonDB.Semantics.Predicates
import SummonDB.Statistics.Distributions

namespace SummonDB.Statistics

/-!
# Exact Frequency Tables, Non-NULL NDV, Extrema, Skew, and Join Fan-Out

Generic exact frequency maps over any `DecidableEq` domain (used for both
single-column `Cell` distributions and multi-column `Row` composite distributions),
together with exact semantic laws against SummonDB `Table`, `Pred`, and `joinRows`.
-/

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
      tauto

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
    · simp [freqLookup, maxFreq, h]
    · simp only [freqLookup, h, ↓reduceIte, maxFreq, List.foldr_cons]
      exact le_trans ih (le_max_right _ _)

end WithDecEq

theorem mem_le_maxFreq {fs : List (α × Nat)} {p : α × Nat} (hp : p ∈ fs) :
    p.2 ≤ maxFreq fs := by
  induction fs with
  | nil => cases hp
  | cons q rest ih =>
    rcases List.mem_cons.mp hp with rfl | hmem
    · simp [maxFreq]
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

/-- Cauchy-Schwarz / Jensen skew lower bound: `(∑ fᵢ)² ≤ NDV * (∑ fᵢ²)`.
Self-join inner-equijoin cardinality is always at least the uniform estimate `N² / NDV`. -/
theorem sq_freqSum_le_length_mul_sumSqFreq (fs : List (α × Nat)) :
    freqSum fs * freqSum fs ≤ fs.length * sumSqFreq fs := by
  induction fs with
  | nil => simp [freqSum, sumSqFreq]
  | cons p rest ih =>
    simp only [freqSum, sumSqFreq, List.length_cons, List.map_cons, List.sum_cons] at *
    set c := p.2
    set S := (rest.map Prod.snd).sum
    set Q := (rest.map fun q => q.2 * q.2).sum
    set m := rest.length
    rcases Nat.eq_zero_or_pos m with hm | hm
    · have hrest : rest = [] := List.eq_nil_of_length_eq_zero hm
      subst hrest
      simp [S, Q, m]
    · have hmul : m * ((c + S) * (c + S)) ≤ m * ((m + 1) * (c * c + Q)) := by
        have hih : S * S ≤ m * Q := ih
        have hsq : (0 : Int) ≤ ((m : Int) * (c : Int) - (S : Int)) * ((m : Int) * (c : Int) - (S : Int)) :=
          mul_self_nonneg _
        have hihZ : (S : Int) * (S : Int) ≤ (m : Int) * (Q : Int) := by exact_mod_cast hih
        have hmZ : (0 : Int) ≤ (m : Int) := by exact_mod_cast Nat.zero_le m
        have hgoalZ :
            (m : Int) * (((c : Int) + (S : Int)) * ((c : Int) + (S : Int))) ≤
            (m : Int) * (((m : Int) + 1) * ((c : Int) * (c : Int) + (Q : Int))) := by
          nlinarith
        exact_mod_cast hgoalZ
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

/-!
### Exact Equi-Join Fan-Out and Self-Join Skew Laws
-/

private theorem atCol_append_left {a b : Row} {i : Nat} (hi : i < a.length) :
    Row.atCol (a ++ b) i = Row.atCol a i := by
  simp [Row.atCol, List.getElem?_append_left hi]

private theorem atCol_append_right {a b : Row} {i : Nat} :
    Row.atCol (a ++ b) (a.length + i) = Row.atCol b i := by
  simp [Row.atCol, List.getElem?_append_right (Nat.le_add_right a.length i)]

private theorem test_equijoin_row {a b : Row} {w1 c1 c2 : Nat}
    (hlen : a.length = w1) (hc1 : c1 < w1) :
    test (.eq (.col c1) (.col (w1 + c2))) (a ++ b) =
      test (.eq (.col c2) (.lit (Row.atCol a c1))) b := by
  have h1 : Row.atCol (a ++ b) c1 = Row.atCol a c1 := atCol_append_left (hlen ▸ hc1)
  have h2 : Row.atCol (a ++ b) (w1 + c2) = Row.atCol b c2 := by
    rw [← hlen]; exact atCol_append_right
  simp only [test, Pred.eval, Expr.eval, h1, h2, Cell.sqlEq, Truth.accept]
  by_cases ha : Row.atCol a c1 = .null <;> by_cases hb : Row.atCol b c2 = .null
  · simp [ha, hb]
  · simp [ha, hb]
  · simp [ha, hb]
  · simp only [ha, hb, or_self, ↓reduceIte, Option.getD_some]
    by_cases heq : Row.atCol a c1 = Row.atCol b c2
    · simp [heq]
    · have hne : Row.atCol b c2 ≠ Row.atCol a c1 := Ne.symm heq
      simp [heq, hne]

/-- Exact inner equi-join cardinality equals the inner product of the two exact non-NULL
frequency maps. -/
theorem inner_equijoin_length (l r : Table) (w1 c1 c2 : Nat)
    (hw1 : ∀ a ∈ l, a.length = w1) (hc1 : c1 < w1) :
    (joinRows .inner (.eq (.col c1) (.col (w1 + c2))) l r).length =
      freqInnerProduct (collectFreqs l c1) (collectFreqs r c2) := by
  unfold joinRows
  simp only
  have hstep :
      (((l.flatMap fun a => r.map (a ++ ·)).filter (test (.eq (.col c1) (.col (w1 + c2)))))).length =
      (l.map fun a => freqLookup (collectFreqs r c2) (Row.atCol a c1)).sum := by
    induction l with
    | nil => simp
    | cons a ls ih =>
      have ha : a.length = w1 := hw1 a (List.mem_cons_self ..)
      have hls : ∀ x ∈ ls, x.length = w1 := fun x hx => hw1 x (List.mem_cons_of_mem _ hx)
      simp only [List.flatMap_cons, List.filter_append, List.length_append, List.map_cons,
        List.sum_cons]
      rw [ih hls]
      congr 1
      rw [List.filter_map, List.length_map]
      have hcongr :
          r.filter (test (.eq (.col c1) (.col (w1 + c2))) ∘ (a ++ ·)) =
          r.filter (test (.eq (.col c2) (.lit (Row.atCol a c1)))) := by
        apply List.filter_congr
        intro b _
        exact test_equijoin_row ha hc1
      rw [hcongr]
      exact filter_eq_length r c2 (Row.atCol a c1)
  rw [hstep]
  have hnull_zero : freqLookup (collectFreqs r c2) .null = 0 := by
    rw [collectFreqs_lookup]; simp
  have hfilter_nonnull :
      ∀ l' : Table,
        (l'.map fun a => freqLookup (collectFreqs r c2) (Row.atCol a c1)).sum =
        ((nonNullCells l' c1).map (freqLookup (collectFreqs r c2))).sum := by
    intro l'
    unfold nonNullCells columnCells
    induction l' with
    | nil => simp
    | cons a ls ih =>
      simp only [List.map_cons, List.filter_cons, List.sum_cons]
      by_cases h : Row.atCol a c1 = .null
      · simp [h, hnull_zero, ih]
      · have hne : (Row.atCol a c1 != .null) = true := by simp [h]
        simp [hne, ih]
  rw [hfilter_nonnull l]
  exact sum_map_eq_sum_buildFreqTable (nonNullCells l c1) (freqLookup (collectFreqs r c2))

/-- Exact self-join inner equi-join cardinality equals `∑ fᵢ²`. -/
theorem self_equijoin_length (t : Table) (w c : Nat)
    (hw : ∀ a ∈ t, a.length = w) (hc : c < w) :
    (joinRows .inner (.eq (.col c) (.col (w + c))) t t).length =
      sumSqFreq (collectFreqs t c) := by
  rw [inner_equijoin_length t t w c c hw hc]
  exact freqInnerProduct_self (collectFreqs_nodup t c)

/-- Fundamental skew lower bound on self-join cardinality:
`nonNullCount² ≤ nonNullNDV * selfJoinRows`. -/
theorem self_equijoin_skew_lower_bound (t : Table) (w c : Nat)
    (hw : ∀ a ∈ t, a.length = w) (hc : c < w) :
    nonNullCount t c * nonNullCount t c ≤
      nonNullNDV t c * (joinRows .inner (.eq (.col c) (.col (w + c))) t t).length := by
  rw [self_equijoin_length t w c hw hc, ← collectFreqs_sum t c]
  exact sq_freqSum_le_length_mul_sumSqFreq (collectFreqs t c)

/-- Exact semijoin equi-join cardinality equals `freqSemiCount`. -/
theorem semi_equijoin_length (l r : Table) (w1 c1 c2 : Nat)
    (hw1 : ∀ a ∈ l, a.length = w1) (hc1 : c1 < w1) :
    (joinRows .semi (.eq (.col c1) (.col (w1 + c2))) l r).length =
      freqSemiCount (collectFreqs l c1) (collectFreqs r c2) := by
  unfold joinRows
  simp only [limitRows]
  have hstep :
      (l.filter fun a => !(r.filter fun b => test (.eq (.col c1) (.col (w1 + c2))) (a ++ b)).isEmpty).length =
      ((nonNullCells l c1).map fun v => if 0 < freqLookup (collectFreqs r c2) v then 1 else 0).sum := by
    unfold nonNullCells columnCells
    induction l with
    | nil => simp
    | cons a ls ih =>
      have ha : a.length = w1 := hw1 a (List.mem_cons_self ..)
      have hls : ∀ x ∈ ls, x.length = w1 := fun x hx => hw1 x (List.mem_cons_of_mem _ hx)
      have hcongr :
          (r.filter fun b => test (.eq (.col c1) (.col (w1 + c2))) (a ++ b)) =
          r.filter (test (.eq (.col c2) (.lit (Row.atCol a c1)))) := by
        apply List.filter_congr
        intro b _
        exact test_equijoin_row ha hc1
      have hnonempty :
          (!(r.filter fun b => test (.eq (.col c1) (.col (w1 + c2))) (a ++ b)).isEmpty) =
          decide (0 < freqLookup (collectFreqs r c2) (Row.atCol a c1)) := by
        rw [hcongr]
        have hlen := filter_eq_length r c2 (Row.atCol a c1)
        cases hf : r.filter (test (.eq (.col c2) (.lit (Row.atCol a c1)))) with
        | nil =>
          rw [hf] at hlen
          simp [← hlen]
        | cons x xs =>
          rw [hf] at hlen
          simp [← hlen]
      simp only [List.filter_cons, List.map_cons, hnonempty]
      by_cases hnull : Row.atCol a c1 = .null
      · have hzero : freqLookup (collectFreqs r c2) .null = 0 := by
          rw [collectFreqs_lookup]; simp
        simp [hnull, hzero, ih hls]
      · have hne : (Row.atCol a c1 != .null) = true := by simp [hnull]
        by_cases hpos : 0 < freqLookup (collectFreqs r c2) (Row.atCol a c1)
        · simp [hne, hpos, ih hls]
          omega
        · simp [hne, hpos, ih hls]
  rw [hstep, sum_map_eq_sum_buildFreqTable]
  change ((collectFreqs l c1).map fun p => p.2 * if 0 < freqLookup (collectFreqs r c2) p.1 then 1 else 0).sum =
    freqSemiCount (collectFreqs l c1) (collectFreqs r c2)
  unfold freqSemiCount
  induction (collectFreqs l c1) with
  | nil => simp
  | cons p rest ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    rw [ih]
    by_cases h : 0 < freqLookup (collectFreqs r c2) p.1
    · simp [h]
    · simp [h]

/-- Exact antijoin equi-join cardinality is `l.length - freqSemiCount`. -/
theorem anti_equijoin_length (l r : Table) (w1 c1 c2 : Nat)
    (hw1 : ∀ a ∈ l, a.length = w1) (hc1 : c1 < w1) :
    (joinRows .anti (.eq (.col c1) (.col (w1 + c2))) l r).length =
      l.length - freqSemiCount (collectFreqs l c1) (collectFreqs r c2) := by
  rw [← semi_equijoin_length l r w1 c1 c2 hw1 hc1]
  unfold joinRows
  simp only [limitRows]
  have hsum :
      ∀ l' : Table,
        (l'.filter fun a => (r.filter fun b => test (.eq (.col c1) (.col (w1 + c2))) (a ++ b)).isEmpty).length +
        (l'.filter fun a => !(r.filter fun b => test (.eq (.col c1) (.col (w1 + c2))) (a ++ b)).isEmpty).length =
        l'.length := by
    intro l'
    induction l' with
    | nil => simp
    | cons a ls ih =>
      simp only [List.filter_cons, List.length_cons]
      cases (r.filter fun b => test (.eq (.col c1) (.col (w1 + c2))) (a ++ b)).isEmpty <;>
        simp <;> omega
  have := hsum l
  omega

end SummonDB.Statistics
