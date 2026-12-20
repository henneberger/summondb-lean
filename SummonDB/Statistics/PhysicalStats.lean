import SummonDB.Statistics.Profile
import SummonDB.Statistics.Distributions
import SummonDB.Statistics.ZoneSummary

namespace SummonDB.Statistics


/-!
# Physical Statistics (#23–#30)

Formal models, collectors, and soundness/bound proofs for physical storage and
execution statistics:
- **#23** Variable-width column distributions (`VarWidthDistribution`)
- **#24** Encoded vs decoded widths (`ColumnWidthStats`, `TableWidthSummary`)
- **#25** Compression ratios by column (`ColumnCompressionStats`)
- **#26** Physical clustering & ordering quality (`ClusteringStats`)
- **#27** Fragmentation & occupancy (`SegmentOccupancy`, `FragmentationStats`)
- **#28** Expected bytes accessed per predicate (`PredicateAccessEstimate`)
- **#29** Expected fragments accessed per predicate (`PredicateAccessEstimate`)
- **#30** Distribution imbalance across workers (`WorkerDistributionStats`)
-/

/-!
## Shared List Arithmetic Helpers
-/

/-- Minimum element of a non-empty list of natural numbers (0 for empty). -/
def listMinNat : List Nat → Nat
  | [] => 0
  | x :: xs => xs.foldl min x

/-- Maximum element of a list of natural numbers (0 for empty). -/
def listMaxNat (xs : List Nat) : Nat :=
  xs.foldl max 0

/-- Sum of squares of a list of natural numbers. -/
def listSumSqNat (xs : List Nat) : Nat :=
  (xs.map fun x => x * x).sum

/-- Sort a list of natural numbers in ascending order. -/
def sortNat (xs : List Nat) : List Nat :=
  xs.mergeSort (· ≤ ·)

/-- Compute the `pct`-th percentile (`0..100`) from an ascending-sorted list of `Nat`. -/
def percentileSorted (sorted : List Nat) (pct : Nat) : Nat :=
  match sorted with
  | [] => 0
  | _ :: _ =>
    let idx := ((sorted.length - 1) * min pct 100) / 100
    sorted[idx]?.getD 0

private theorem foldl_min_le_init (xs : List Nat) (init : Nat) :
    xs.foldl min init ≤ init := by
  induction xs generalizing init with
  | nil => exact le_rfl
  | cons a rest ih =>
    simp only [List.foldl_cons]
    exact le_trans (ih (min init a)) (Nat.min_le_left init a)

private theorem foldl_min_le_mem (xs : List Nat) (init : Nat) {y : Nat} (hy : y ∈ xs) :
    xs.foldl min init ≤ y := by
  induction xs generalizing init with
  | nil => cases hy
  | cons x rest ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hy with rfl | hmem
    · exact le_trans (foldl_min_le_init rest (min init y)) (Nat.min_le_right init y)
    · exact ih (min init x) hmem

private theorem init_le_foldl_max (xs : List Nat) (init : Nat) :
    init ≤ xs.foldl max init := by
  induction xs generalizing init with
  | nil => exact le_rfl
  | cons x rest ih =>
    simp only [List.foldl_cons]
    exact le_trans (Nat.le_max_left init x) (ih (max init x))

private theorem mem_le_foldl_max (xs : List Nat) (init : Nat) {y : Nat} (hy : y ∈ xs) :
    y ≤ xs.foldl max init := by
  induction xs generalizing init with
  | nil => cases hy
  | cons x rest ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hy with rfl | hmem
    · exact le_trans (Nat.le_max_right init y) (init_le_foldl_max rest (max init y))
    · exact ih (max init x) hmem

theorem listMinNat_le_mem {xs : List Nat} {y : Nat} (hy : y ∈ xs) :
    listMinNat xs ≤ y := by
  cases xs with
  | nil => cases hy
  | cons x rest =>
    unfold listMinNat
    rcases List.mem_cons.mp hy with rfl | hmem
    · exact foldl_min_le_init rest y
    · exact foldl_min_le_mem rest x hmem

theorem mem_le_listMaxNat {xs : List Nat} {y : Nat} (hy : y ∈ xs) :
    y ≤ listMaxNat xs :=
  mem_le_foldl_max xs 0 hy

theorem listMinNat_le_listMaxNat (xs : List Nat) :
    listMinNat xs ≤ listMaxNat xs := by
  cases xs with
  | nil => simp [listMinNat, listMaxNat]
  | cons a rest =>
    exact le_trans (listMinNat_le_mem (List.mem_cons_self ..))
      (mem_le_listMaxNat (List.mem_cons_self ..))

private theorem length_mul_le_sum_of_all_ge (xs : List Nat) (m : Nat)
    (h : ∀ x ∈ xs, m ≤ x) :
    xs.length * m ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    simp only [List.length_cons, List.sum_cons, Nat.add_mul, Nat.one_mul]
    have ha := h a (List.mem_cons_self ..)
    have hr := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    omega

private theorem sum_le_length_mul_of_all_le (xs : List Nat) (M : Nat)
    (h : ∀ x ∈ xs, x ≤ M) :
    xs.sum ≤ xs.length * M := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    simp only [List.length_cons, List.sum_cons, Nat.add_mul, Nat.one_mul]
    have ha := h a (List.mem_cons_self ..)
    have hr := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    omega

theorem length_mul_listMinNat_le_sum (xs : List Nat) :
    xs.length * listMinNat xs ≤ xs.sum :=
  length_mul_le_sum_of_all_ge xs (listMinNat xs) fun _ hx => listMinNat_le_mem hx

theorem sum_le_length_mul_listMaxNat (xs : List Nat) :
    xs.sum ≤ xs.length * listMaxNat xs :=
  sum_le_length_mul_of_all_le xs (listMaxNat xs) fun _ hx => mem_le_listMaxNat hx

theorem listMinNat_le_avg {xs : List Nat} (hne : 0 < xs.length) :
    listMinNat xs ≤ xs.sum / xs.length := by
  have h := length_mul_listMinNat_le_sum xs
  exact (Nat.le_div_iff_mul_le hne).mpr (by simpa [Nat.mul_comm] using h)

theorem avg_le_listMaxNat {xs : List Nat} (hne : 0 < xs.length) :
    xs.sum / xs.length ≤ listMaxNat xs := by
  have h := sum_le_length_mul_listMaxNat xs
  have hlt : xs.sum < (listMaxNat xs + 1) * xs.length := by
    have : (listMaxNat xs + 1) * xs.length = xs.length * listMaxNat xs + xs.length := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
    omega
  have hdiv := (Nat.div_lt_iff_lt_mul hne).mpr hlt
  omega

/-- Cauchy–Schwarz inequality for lists of natural numbers: `(∑ xᵢ)² ≤ n · ∑ xᵢ²`. -/
theorem sq_sum_le_length_mul_sumSq (xs : List Nat) :
    xs.sum * xs.sum ≤ xs.length * listSumSqNat xs := by
  induction xs with
  | nil => simp [listSumSqNat]
  | cons a rest ih =>
    simp only [List.sum_cons, List.length_cons, listSumSqNat, List.map_cons]
    have h2ab : 2 * a * rest.sum ≤ rest.length * (a * a) + listSumSqNat rest := by
      clear ih
      induction rest with
      | nil => simp [listSumSqNat]
      | cons b bs ihb =>
        simp only [List.sum_cons, List.length_cons, listSumSqNat, List.map_cons] at ihb ⊢
        have hsq : 2 * a * b ≤ a * a + b * b := by
          rcases Nat.le_total a b with hle | hle
          · set d := b - a
            have hb : b = a + d := (Nat.add_sub_of_le hle).symm
            rw [hb]
            have h1 : 2 * a * (a + d) = 2 * (a * a) + 2 * (a * d) := by
              rw [Nat.mul_add, Nat.mul_assoc, Nat.mul_assoc]
            have h2 : (a + d) * (a + d) = a * a + 2 * (a * d) + d * d := by
              rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm d a, Nat.two_mul]
              omega
            rw [h1, h2]; omega
          · set d := a - b
            have ha : a = b + d := (Nat.add_sub_of_le hle).symm
            rw [ha]
            have h1 : 2 * (b + d) * b = 2 * (b * b) + 2 * (b * d) := by
              rw [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_comm d b]
            have h2 : (b + d) * (b + d) = b * b + 2 * (b * d) + d * d := by
              rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm d b, Nat.two_mul]
              omega
            rw [h1, h2]; omega
        have hmul : (bs.length + 1) * (a * a) = bs.length * (a * a) + a * a := by
          rw [Nat.add_mul, Nat.one_mul]
        have hmul2 : 2 * a * (b + bs.sum) = 2 * a * b + 2 * a * bs.sum := Nat.mul_add _ _ _
        omega
    unfold listSumSqNat at ih h2ab
    have h1 : (a + rest.sum) * (a + rest.sum) =
        a * a + 2 * a * rest.sum + rest.sum * rest.sum := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm rest.sum a, Nat.two_mul, Nat.add_mul]
      omega
    have h2 : (rest.length + 1) * (a * a + (rest.map fun x => x * x).sum) =
        rest.length * (a * a) + rest.length * (rest.map fun x => x * x).sum +
        a * a + (rest.map fun x => x * x).sum := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]
      omega
    omega

private theorem sortNat_perm (xs : List Nat) : (sortNat xs).Perm xs :=
  List.mergeSort_perm xs (· ≤ ·)

private theorem sortNat_pairwise (xs : List Nat) :
    (sortNat xs).Pairwise (· ≤ ·) := by
  unfold sortNat
  have h := List.pairwise_iff_getElem.mp (List.sorted_mergeSort
    (le := fun a b : Nat => decide (a ≤ b))
    (by intro a b c h1 h2; simp at h1 h2 ⊢; omega)
    (by intro a b; simp; omega)
    xs)
  exact List.pairwise_iff_getElem.mpr fun i j hi hj hij => by
    have := h i j hi hj hij
    exact of_decide_eq_true this

private theorem getElem_le_of_pairwise {xs : List Nat} (hp : xs.Pairwise (· ≤ ·))
    {i j : Nat} (hi : i < xs.length) (hj : j < xs.length) (hij : i ≤ j) :
    xs[i] ≤ xs[j] := by
  rcases Nat.eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp hp i j hi hj hlt

theorem percentileSorted_mono {xs : List Nat} (hp : xs.Pairwise (· ≤ ·))
    {p1 p2 : Nat} (h : p1 ≤ p2) :
    percentileSorted xs p1 ≤ percentileSorted xs p2 := by
  cases xs with
  | nil => simp [percentileSorted]
  | cons a rest =>
    unfold percentileSorted
    set n := (a :: rest).length
    have hn : 0 < n := by simp [n]
    set i1 := ((n - 1) * min p1 100) / 100
    set i2 := ((n - 1) * min p2 100) / 100
    have hi1_le_i2 : i1 ≤ i2 := by
      apply Nat.div_le_div_right
      exact Nat.mul_le_mul_left _ (by omega)
    have hi2_lt : i2 < n := by
      have hmin : min p2 100 ≤ 100 := Nat.min_le_right _ _
      have hmul : (n - 1) * min p2 100 ≤ (n - 1) * 100 := Nat.mul_le_mul_left _ hmin
      have hdiv : i2 ≤ n - 1 := by
        calc i2 = ((n - 1) * min p2 100) / 100 := rfl
          _ ≤ ((n - 1) * 100) / 100 := Nat.div_le_div_right hmul
          _ = n - 1 := Nat.mul_div_cancel _ (by omega)
      omega
    have hi1_lt : i1 < n := lt_of_le_of_lt hi1_le_i2 hi2_lt
    simp only [List.getElem?_eq_getElem hi1_lt, List.getElem?_eq_getElem hi2_lt, Option.getD_some]
    exact getElem_le_of_pairwise hp hi1_lt hi2_lt hi1_le_i2

theorem listMinNat_le_percentileSorted {xs : List Nat} (p : Nat) :
    listMinNat xs ≤ percentileSorted xs p := by
  cases xs with
  | nil => simp [listMinNat, percentileSorted]
  | cons a rest =>
    unfold percentileSorted
    set n := (a :: rest).length
    have hn : 0 < n := by simp [n]
    set idx := ((n - 1) * min p 100) / 100
    have hidx_lt : idx < n := by
      have hmul : (n - 1) * min p 100 ≤ (n - 1) * 100 :=
        Nat.mul_le_mul_left _ (Nat.min_le_right _ _)
      have hdiv : idx ≤ n - 1 := by
        calc idx ≤ ((n - 1) * 100) / 100 := Nat.div_le_div_right hmul
          _ = n - 1 := Nat.mul_div_cancel _ (by omega)
      omega
    simp only [List.getElem?_eq_getElem hidx_lt, Option.getD_some]
    exact listMinNat_le_mem (List.getElem_mem hidx_lt)

theorem percentileSorted_le_listMaxNat {xs : List Nat} (p : Nat) :
    percentileSorted xs p ≤ listMaxNat xs := by
  cases xs with
  | nil => simp [listMaxNat, percentileSorted]
  | cons a rest =>
    unfold percentileSorted
    set n := (a :: rest).length
    have hn : 0 < n := by simp [n]
    set idx := ((n - 1) * min p 100) / 100
    have hidx_lt : idx < n := by
      have hmul : (n - 1) * min p 100 ≤ (n - 1) * 100 :=
        Nat.mul_le_mul_left _ (Nat.min_le_right _ _)
      have hdiv : idx ≤ n - 1 := by
        calc idx ≤ ((n - 1) * 100) / 100 := Nat.div_le_div_right hmul
          _ = n - 1 := Nat.mul_div_cancel _ (by omega)
      omega
    simp only [List.getElem?_eq_getElem hidx_lt, Option.getD_some]
    exact mem_le_listMaxNat (List.getElem_mem hidx_lt)

private theorem list_le_sum_of_mem {xs : List Nat} {x : Nat} (hx : x ∈ xs) :
    x ≤ xs.sum := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · omega
    · have := ih hmem; omega

private theorem list_max_mem : ∀ (bs : List Nat) (init : Nat),
    bs.foldl max init = init ∨ bs.foldl max init ∈ bs
  | [], _ => Or.inl rfl
  | c :: cs, init => by
    simp only [List.foldl_cons]
    rcases list_max_mem cs (max init c) with heq | hmem
    · rw [heq]
      by_cases hic : init ≤ c
      · exact Or.inr (by rw [Nat.max_eq_right hic]; exact List.mem_cons_self ..)
      · exact Or.inl (Nat.max_eq_left (Nat.le_of_not_le hic))
    · exact Or.inr (List.mem_cons_of_mem _ hmem)

private theorem listMinNat_eq_of_perm {xs ys : List Nat} (h : xs.Perm ys) :
    listMinNat xs = listMinNat ys := by
  cases xs with
  | nil =>
    have hnil : ys = [] := h.eq_nil
    subst hnil; rfl
  | cons a rest =>
    cases ys with
    | nil =>
      exact absurd h.symm.eq_nil (List.cons_ne_nil a rest)
    | cons b rest' =>
      have h1 : listMinNat (a :: rest) ≤ listMinNat (b :: rest') := by
        have hmem_b : listMinNat (b :: rest') ∈ b :: rest' := by
          clear h a rest
          induction rest' generalizing b with
          | nil => simp [listMinNat]
          | cons c cs ih =>
            unfold listMinNat
            simp only [List.foldl_cons]
            have hrec := ih (min b c)
            unfold listMinNat at hrec
            rcases List.mem_cons.mp hrec with heq | hmem
            · by_cases hbc : b ≤ c
              · rw [Nat.min_eq_left hbc] at heq
                simpa [listMinNat, heq] using (Or.inl rfl : b = b ∨ b ∈ c :: cs)
              · rw [Nat.min_eq_right (Nat.le_of_not_le hbc)] at heq
                simpa [listMinNat, heq] using (Or.inr (Or.inl rfl) : c = b ∨ c = c ∨ c ∈ cs)
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem)
        exact listMinNat_le_mem (h.mem_iff.mpr hmem_b)
      have h2 : listMinNat (b :: rest') ≤ listMinNat (a :: rest) := by
        have hmem_a : listMinNat (a :: rest) ∈ a :: rest := by
          clear h b rest' h1
          induction rest generalizing a with
          | nil => simp [listMinNat]
          | cons c cs ih =>
            unfold listMinNat
            simp only [List.foldl_cons]
            have hrec := ih (min a c)
            unfold listMinNat at hrec
            rcases List.mem_cons.mp hrec with heq | hmem
            · by_cases hac : a ≤ c
              · rw [Nat.min_eq_left hac] at heq
                simpa [listMinNat, heq] using (Or.inl rfl : a = a ∨ a ∈ c :: cs)
              · rw [Nat.min_eq_right (Nat.le_of_not_le hac)] at heq
                simpa [listMinNat, heq] using (Or.inr (Or.inl rfl) : c = a ∨ c = c ∨ c ∈ cs)
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem)
        exact listMinNat_le_mem (h.mem_iff.mp hmem_a)
      omega

private theorem listMaxNat_eq_of_perm {xs ys : List Nat} (h : xs.Perm ys) :
    listMaxNat xs = listMaxNat ys := by
  have hmem_max : ∀ zs : List Nat, zs ≠ [] → listMaxNat zs ∈ zs := by
    intro zs hne
    cases zs with
    | nil => exact absurd rfl hne
    | cons a rest =>
      have hfold : ∀ (bs : List Nat) (init : Nat),
          bs.foldl max init = init ∨ bs.foldl max init ∈ bs := by
        intro bs
        induction bs with
        | nil => intro init; left; rfl
        | cons c cs ih =>
          intro init
          simp only [List.foldl_cons]
          rcases ih (max init c) with heq | hmem
          · rw [heq]
            by_cases hic : init ≤ c
            · right; rw [Nat.max_eq_right hic]; exact List.mem_cons_self ..
            · left; rw [Nat.max_eq_left (Nat.le_of_not_le hic)]
          · right; exact List.mem_cons_of_mem _ hmem
      unfold listMaxNat
      simp only [List.foldl_cons, Nat.max_eq_right (Nat.zero_le a)]
      rcases hfold rest a with heq | hmem
      · rw [heq]; exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ hmem
  cases xs with
  | nil =>
    have hnil : ys = [] := h.eq_nil
    subst hnil; rfl
  | cons a rest =>
    cases ys with
    | nil => exact absurd h.symm.eq_nil (List.cons_ne_nil a rest)
    | cons b rest' =>
      have h1 : listMaxNat (a :: rest) ≤ listMaxNat (b :: rest') :=
        mem_le_listMaxNat (h.mem_iff.mp (hmem_max _ (List.cons_ne_nil _ _)))
      have h2 : listMaxNat (b :: rest') ≤ listMaxNat (a :: rest) :=
        mem_le_listMaxNat (h.mem_iff.mpr (hmem_max _ (List.cons_ne_nil _ _)))
      omega

/-!
## #23 Variable-Width Column Distributions
-/

/-- Decoded in-memory byte width of a scalar `Atom`. -/
def atomDecodedBytes : Atom → Nat
  | .null => 0
  | .bool _ => 1
  | .date _ => 4
  | .timestamp _ => 8
  | .interval _ => 8
  | .num _ => 16
  | .text s => s.utf8ByteSize
  | .binary bs => bs.length

/-- Decoded in-memory byte width of a `Cell` (fixed-width scalars, UTF-8 text,
raw binary, or length-prefixed nested containers). -/
def cellDecodedBytes : Cell → Nat
  | .scalar a => atomDecodedBytes a
  | .array xs => 4 + (xs.map atomDecodedBytes).sum
  | .record fields => 4 + (fields.map fun p => p.1.utf8ByteSize + atomDecodedBytes p.2).sum
  | .map entries => 4 + (entries.map fun p => atomDecodedBytes p.1 + atomDecodedBytes p.2).sum

/-- True when a `Cell` carries a variable-width payload (text, binary, or nested container). -/
def Cell.isVarWidth : Cell → Bool
  | .scalar (.text _) => true
  | .scalar (.binary _) => true
  | .array _ => true
  | .record _ => true
  | .map _ => true
  | .scalar _ => false

/-- Non-NULL decoded byte widths for column `col` in `t`. -/
def nonNullWidths (t : Table) (col : Nat) : List Nat :=
  (nonNullCells t col).map cellDecodedBytes

/-- Distribution of decoded byte widths for a (potentially variable-width) column. -/
structure VarWidthDistribution where
  rowCount : Nat
  nonNullCount : Nat
  varWidthCount : Nat
  totalBytes : Nat
  minBytes : Nat
  maxBytes : Nat
  avgBytes : Nat
  p50Bytes : Nat
  p95Bytes : Nat
  p99Bytes : Nat
  provenance : StatProvenance := {}
  deriving Repr, DecidableEq

/-- Collect exact variable-width byte distribution statistics for column `col` in `t`. -/
def cellIsVarWidth : Cell → Bool
  | .scalar (.text _) | .scalar (.binary _) | .array _ | .record _ | .map _ => true
  | _ => false

def collectVarWidthDistribution (t : Table) (col : Nat) (epoch : Nat := 0) :
    VarWidthDistribution :=
  let widths := nonNullWidths t col
  let sorted := sortNat widths
  let nn := widths.length
  let tot := widths.sum
  { rowCount := t.length
    nonNullCount := nn
    varWidthCount := t.countP (fun r => cellIsVarWidth (Row.atCol r col))
    totalBytes := tot
    minBytes := listMinNat widths
    maxBytes := listMaxNat widths
    avgBytes := if nn = 0 then 0 else tot / nn
    p50Bytes := percentileSorted sorted 50
    p95Bytes := percentileSorted sorted 95
    p99Bytes := percentileSorted sorted 99
    provenance := { method := .exact, epoch := epoch, stale := false } }

/-- Sanity validator for `VarWidthDistribution` invariants. -/
def VarWidthDistribution.consistent (d : VarWidthDistribution) : Bool :=
  !d.provenance.stale &&
  decide (d.nonNullCount ≤ d.rowCount) &&
  decide (d.varWidthCount ≤ d.rowCount) &&
  decide (d.nonNullCount * d.minBytes ≤ d.totalBytes) &&
  decide (d.totalBytes ≤ d.nonNullCount * d.maxBytes) &&
  decide (d.minBytes ≤ d.p50Bytes) &&
  decide (d.p50Bytes ≤ d.p95Bytes) &&
  decide (d.p95Bytes ≤ d.p99Bytes) &&
  decide (d.p99Bytes ≤ d.maxBytes) &&
  (d.nonNullCount == 0 || (decide (d.minBytes ≤ d.avgBytes) && decide (d.avgBytes ≤ d.maxBytes)))

theorem collectVarWidthDistribution_totalBytes_bounds (t : Table) (col epoch : Nat) :
    let d := collectVarWidthDistribution t col epoch
    d.nonNullCount * d.minBytes ≤ d.totalBytes ∧ d.totalBytes ≤ d.nonNullCount * d.maxBytes := by
  dsimp only [collectVarWidthDistribution]
  exact ⟨length_mul_listMinNat_le_sum _, sum_le_length_mul_listMaxNat _⟩

theorem collectVarWidthDistribution_avg_bounds (t : Table) (col epoch : Nat)
    (hne : 0 < (collectVarWidthDistribution t col epoch).nonNullCount) :
    let d := collectVarWidthDistribution t col epoch
    d.minBytes ≤ d.avgBytes ∧ d.avgBytes ≤ d.maxBytes := by
  dsimp only [collectVarWidthDistribution] at hne ⊢
  have hne' : (nonNullWidths t col).length ≠ 0 := by omega
  simp only [hne', ↓reduceIte]
  exact ⟨listMinNat_le_avg hne, avg_le_listMaxNat hne⟩

theorem collectVarWidthDistribution_percentiles_mono (t : Table) (col epoch : Nat) :
    let d := collectVarWidthDistribution t col epoch
    d.minBytes ≤ d.p50Bytes ∧
    d.p50Bytes ≤ d.p95Bytes ∧
    d.p95Bytes ≤ d.p99Bytes ∧
    d.p99Bytes ≤ d.maxBytes := by
  dsimp only [collectVarWidthDistribution]
  have hp := sortNat_pairwise (nonNullWidths t col)
  have hperm := sortNat_perm (nonNullWidths t col)
  have hmin : listMinNat (nonNullWidths t col) = listMinNat (sortNat (nonNullWidths t col)) :=
    (listMinNat_eq_of_perm hperm).symm
  have hmax : listMaxNat (nonNullWidths t col) = listMaxNat (sortNat (nonNullWidths t col)) :=
    (listMaxNat_eq_of_perm hperm).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hmin]; exact listMinNat_le_percentileSorted 50
  · exact percentileSorted_mono hp (by omega)
  · exact percentileSorted_mono hp (by omega)
  · rw [hmax]; exact percentileSorted_le_listMaxNat 99

theorem collectVarWidthDistribution_consistent (t : Table) (col epoch : Nat) :
    (collectVarWidthDistribution t col epoch).consistent = true := by
  unfold VarWidthDistribution.consistent
  have hbounds := collectVarWidthDistribution_totalBytes_bounds t col epoch
  have hpct := collectVarWidthDistribution_percentiles_mono t col epoch
  have hnn_le : (collectVarWidthDistribution t col epoch).nonNullCount ≤
      (collectVarWidthDistribution t col epoch).rowCount := by
    simp only [collectVarWidthDistribution, nonNullWidths, List.length_map]
    exact nonNullCount_le_length t col
  have hvw_le : (collectVarWidthDistribution t col epoch).varWidthCount ≤
      (collectVarWidthDistribution t col epoch).rowCount := by
    simp only [collectVarWidthDistribution]
    exact List.countP_le_length
  have hstale : (collectVarWidthDistribution t col epoch).provenance.stale = false := rfl
  by_cases h0 : (collectVarWidthDistribution t col epoch).nonNullCount = 0
  · simp [VarWidthDistribution.consistent, hstale, hnn_le, hvw_le, hbounds.1, hbounds.2,
      hpct.1, hpct.2.1, hpct.2.2.1, hpct.2.2.2, h0]
    simp [collectVarWidthDistribution] at h0
    simp [collectVarWidthDistribution, h0]
  · have hpos : 0 < (collectVarWidthDistribution t col epoch).nonNullCount := Nat.pos_of_ne_zero h0
    have havg := collectVarWidthDistribution_avg_bounds t col epoch hpos
    simp [VarWidthDistribution.consistent, hstale, hnn_le, hvw_le, hbounds.1, hbounds.2,
      hpct.1, hpct.2.1, hpct.2.2.1, hpct.2.2.2, havg.1, havg.2]

/-!
## #24 Encoded vs Decoded Widths
-/

/-- Physical storage encoding for a column. -/
inductive ColumnEncoding where
  | plain
  | dictionary
  | rle
  | delta
  | bitpacked
  | lz4
  | zstd
  deriving Repr, DecidableEq, Hashable

/-- Per-column encoded (on-disk/wire) vs decoded (in-memory) byte width statistics. -/
structure ColumnWidthStats where
  col : Nat
  encoding : ColumnEncoding
  rowCount : Nat
  decodedTotalBytes : Nat
  encodedTotalBytes : Nat
  decodedAvgBytes : Nat
  encodedAvgBytes : Nat
  provenance : StatProvenance := {}
  deriving Repr, DecidableEq

/-- Construct `ColumnWidthStats` from observed total decoded and encoded bytes. -/
def mkColumnWidthStats (col : Nat) (encoding : ColumnEncoding)
    (rowCount decodedTotal encodedTotal : Nat) (epoch : Nat := 0) : ColumnWidthStats :=
  { col := col
    encoding := encoding
    rowCount := rowCount
    decodedTotalBytes := decodedTotal
    encodedTotalBytes := encodedTotal
    decodedAvgBytes := if rowCount = 0 then 0 else decodedTotal / rowCount
    encodedAvgBytes := if rowCount = 0 then 0 else encodedTotal / rowCount
    provenance := { method := .exact, epoch := epoch, stale := false } }

/-- Collect `ColumnWidthStats` for column `col` in `t` given its observed encoded byte size. -/
def collectColumnWidthStats (t : Table) (col : Nat) (encoding : ColumnEncoding)
    (encodedTotal : Nat) (epoch : Nat := 0) : ColumnWidthStats :=
  let decodedTotal := (t.map fun r => cellDecodedBytes (Row.atCol r col)).sum
  mkColumnWidthStats col encoding t.length decodedTotal encodedTotal epoch

/-- Total decoded bytes of a single row. -/
def rowDecodedBytes (r : Row) : Nat :=
  (r.map cellDecodedBytes).sum

/-- Total decoded bytes of a table. -/
def tableDecodedBytes (t : Table) : Nat :=
  (t.map rowDecodedBytes).sum

/-- Byte savings achieved by encoding (`0` if encoding expanded the column). -/
def ColumnWidthStats.savingsBytes (w : ColumnWidthStats) : Nat :=
  w.decodedTotalBytes - w.encodedTotalBytes

/-- Byte expansion overhead when encoding is larger than decoded form (`0` if compressed). -/
def ColumnWidthStats.expansionBytes (w : ColumnWidthStats) : Nat :=
  w.encodedTotalBytes - w.decodedTotalBytes

/-- Table-wide encoded vs decoded width summary aggregated across columns. -/
structure TableWidthSummary where
  rowCount : Nat
  columns : List ColumnWidthStats
  totalDecodedBytes : Nat
  totalEncodedBytes : Nat
  avgDecodedRowBytes : Nat
  avgEncodedRowBytes : Nat
  deriving Repr, DecidableEq

/-- Aggregate per-column width statistics into a `TableWidthSummary`. -/
def summarizeTableWidths (rowCount : Nat) (cols : List ColumnWidthStats) : TableWidthSummary :=
  let totDec := (cols.map ColumnWidthStats.decodedTotalBytes).sum
  let totEnc := (cols.map ColumnWidthStats.encodedTotalBytes).sum
  { rowCount := rowCount
    columns := cols
    totalDecodedBytes := totDec
    totalEncodedBytes := totEnc
    avgDecodedRowBytes := if rowCount = 0 then 0 else totDec / rowCount
    avgEncodedRowBytes := if rowCount = 0 then 0 else totEnc / rowCount }

/-- Attach the table's average decoded row width to `PlanStats.rowBytes`. -/
def TableWidthSummary.applyToPlanStats (s : TableWidthSummary) (ps : PlanStats) : PlanStats :=
  { ps with rowBytes := some s.avgDecodedRowBytes }

theorem mkColumnWidthStats_avg_le_total (col : Nat) (enc : ColumnEncoding)
    (n dec encB epoch : Nat) :
    let w := mkColumnWidthStats col enc n dec encB epoch
    w.decodedAvgBytes ≤ w.decodedTotalBytes ∧ w.encodedAvgBytes ≤ w.encodedTotalBytes := by
  dsimp only [mkColumnWidthStats]
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, ↓reduceIte]
    exact ⟨Nat.div_le_self _ _, Nat.div_le_self _ _⟩

theorem mkColumnWidthStats_encoded_le_decoded_avg (col : Nat) (enc : ColumnEncoding)
    (n dec encB epoch : Nat) (hle : encB ≤ dec) :
    (mkColumnWidthStats col enc n dec encB epoch).encodedAvgBytes ≤
    (mkColumnWidthStats col enc n dec encB epoch).decodedAvgBytes := by
  dsimp only [mkColumnWidthStats]
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, ↓reduceIte]
    exact Nat.div_le_div_right hle

theorem ColumnWidthStats.savings_add_encoded {w : ColumnWidthStats}
    (hle : w.encodedTotalBytes ≤ w.decodedTotalBytes) :
    w.savingsBytes + w.encodedTotalBytes = w.decodedTotalBytes := by
  unfold savingsBytes
  omega

theorem summarizeTableWidths_encoded_le_decoded (rowCount : Nat) (cols : List ColumnWidthStats)
    (hle : ∀ c ∈ cols, c.encodedTotalBytes ≤ c.decodedTotalBytes) :
    (summarizeTableWidths rowCount cols).totalEncodedBytes ≤
    (summarizeTableWidths rowCount cols).totalDecodedBytes := by
  dsimp only [summarizeTableWidths]
  induction cols with
  | nil => simp
  | cons c rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have hc := hle c (List.mem_cons_self ..)
    have hr := ih fun x hx => hle x (List.mem_cons_of_mem _ hx)
    omega

/-!
## #25 Compression Ratios by Column
-/

/-- Compression ratio in basis points (`10000` = 1.0x, `20000` = 2.0x compression).
When `encodedBytes = 0` and `decodedBytes = 0`, returns `10000` (1.0x). -/
def compressionRatioBp (decodedBytes encodedBytes : Nat) : Nat :=
  if encodedBytes = 0 then
    if decodedBytes = 0 then 10000 else decodedBytes * 10000
  else
    (decodedBytes * 10000) / encodedBytes

/-- Space ratio in basis points (`encodedBytes / decodedBytes * 10000`).
Values `≤ 10000` indicate space reduction; `10000` means 100% of decoded size. -/
def spaceRatioBp (decodedBytes encodedBytes : Nat) : Nat :=
  if decodedBytes = 0 then 10000
  else (encodedBytes * 10000) / decodedBytes

/-- Per-column compression telemetry derived from decoded and encoded byte counts. -/
structure ColumnCompressionStats where
  col : Nat
  encoding : ColumnEncoding
  decodedBytes : Nat
  encodedBytes : Nat
  compressionRatioBp : Nat
  spaceRatioBp : Nat
  provenance : StatProvenance := {}
  deriving Repr, DecidableEq

/-- Derive `ColumnCompressionStats` from `ColumnWidthStats`. -/
def ColumnWidthStats.toCompressionStats (w : ColumnWidthStats) : ColumnCompressionStats :=
  { col := w.col
    encoding := w.encoding
    decodedBytes := w.decodedTotalBytes
    encodedBytes := w.encodedTotalBytes
    compressionRatioBp := compressionRatioBp w.decodedTotalBytes w.encodedTotalBytes
    spaceRatioBp := spaceRatioBp w.decodedTotalBytes w.encodedTotalBytes
    provenance := w.provenance }

/-- Conservative ceiling estimate of encoded bytes given decoded bytes and a space ratio in bp. -/
def estimateEncodedBytes (decodedBytes ratioBp : Nat) : Nat :=
  (decodedBytes * ratioBp + 9999) / 10000

theorem compressionRatioBp_ge_10000_of_le {decoded encoded : Nat}
    (hpos : 0 < encoded) (hle : encoded ≤ decoded) :
    10000 ≤ compressionRatioBp decoded encoded := by
  unfold compressionRatioBp
  have hne : encoded ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  exact (Nat.le_div_iff_mul_le hpos).mpr (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right 10000 hle)

theorem spaceRatioBp_le_10000_of_le {decoded encoded : Nat}
    (hle : encoded ≤ decoded) :
    spaceRatioBp decoded encoded ≤ 10000 := by
  unfold spaceRatioBp
  by_cases hd : decoded = 0
  · simp [hd]
  · simp only [hd, ↓reduceIte]
    have hpos : 0 < decoded := Nat.pos_of_ne_zero hd
    have hlt : encoded * 10000 < 10001 * decoded := by
      have : encoded * 10000 ≤ decoded * 10000 := Nat.mul_le_mul_right 10000 hle
      omega
    have hdiv := (Nat.div_lt_iff_lt_mul hpos).mpr hlt
    omega

theorem compressionRatioBp_anti_encoded {decoded e1 e2 : Nat}
    (hpos : 0 < e1) (hle : e1 ≤ e2) :
    compressionRatioBp decoded e2 ≤ compressionRatioBp decoded e1 := by
  unfold compressionRatioBp
  have hne1 : e1 ≠ 0 := by omega
  have hne2 : e2 ≠ 0 := by omega
  simp only [hne1, hne2, ↓reduceIte]
  exact Nat.div_le_div_left hle hpos

theorem spaceRatioBp_mono_encoded {decoded e1 e2 : Nat} (hle : e1 ≤ e2) :
    spaceRatioBp decoded e1 ≤ spaceRatioBp decoded e2 := by
  unfold spaceRatioBp
  by_cases hd : decoded = 0
  · simp [hd]
  · simp only [hd, ↓reduceIte]
    exact Nat.div_le_div_right (Nat.mul_le_mul_right 10000 hle)

/-- Product of integer floor compression ratio and space ratio never exceeds `10000²`. -/
theorem compressionRatioBp_mul_spaceRatioBp_le {decoded encoded : Nat}
    (hd : 0 < decoded) (he : 0 < encoded) :
    compressionRatioBp decoded encoded * spaceRatioBp decoded encoded ≤ 10000 * 10000 := by
  unfold compressionRatioBp spaceRatioBp
  have hnd : decoded ≠ 0 := by omega
  have hne : encoded ≠ 0 := by omega
  simp only [hnd, hne, ↓reduceIte]
  have h1 : ((decoded * 10000) / encoded) * encoded ≤ decoded * 10000 := Nat.div_mul_le_self _ _
  have h2 : ((encoded * 10000) / decoded) * decoded ≤ encoded * 10000 := Nat.div_mul_le_self _ _
  have hprod :
      (((decoded * 10000) / encoded) * ((encoded * 10000) / decoded)) * (encoded * decoded) ≤
      (10000 * 10000) * (encoded * decoded) := by
    calc (((decoded * 10000) / encoded) * ((encoded * 10000) / decoded)) * (encoded * decoded)
        = (((decoded * 10000) / encoded) * encoded) * (((encoded * 10000) / decoded) * decoded) := by
          simp only [Nat.mul_assoc, Nat.mul_left_comm]
      _ ≤ (decoded * 10000) * (encoded * 10000) := Nat.mul_le_mul h1 h2
      _ = (10000 * 10000) * (encoded * decoded) := by
          simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  exact Nat.le_of_mul_le_mul_right hprod (Nat.mul_pos he hd)

/-!
## #26 Physical Clustering & Ordering Quality
-/

/-- Count adjacent pairs `(x, y)` in `xs` satisfying `statCellLe x y = true`. -/
def adjacentOrderedPairs : List Cell → Nat
  | [] => 0
  | [_] => 0
  | x :: y :: rest =>
    (if statCellLe x y then 1 else 0) + adjacentOrderedPairs (y :: rest)

/-- Total number of adjacent pairs in a list of length `n`. -/
def adjacentPairCount (n : Nat) : Nat :=
  n - 1

/-- Row-level ordering quality of column `col` in basis points (`0..10000`).
Equals `10000` when non-NULL values are monotonically non-decreasing under `statCellLe`. -/
def orderingQualityBp (t : Table) (col : Nat) : Nat :=
  let cells := nonNullCells t col
  let total := adjacentPairCount cells.length
  if total = 0 then 10000
  else (adjacentOrderedPairs cells * 10000) / total

/-- True when two column zone maps may overlap (or cannot be proven disjoint). -/
def zonesOverlap (z1 z2 : ZoneSummary) : Bool :=
  match z1.bounds, z2.bounds with
  | none, _ => false
  | _, none => false
  | some (lo1, hi1), some (lo2, hi2) =>
    !(statCellLt hi1 lo2 || statCellLt hi2 lo1)

/-- Conservative overlap predicate between two segments on column `col`:
missing zone maps are treated as potentially overlapping. -/
def segmentsOverlapOn (col : Nat) (s1 s2 : FragmentData) : Bool :=
  match s1.zones.lookup col, s2.zones.lookup col with
  | some z1, some z2 => zonesOverlap z1 z2
  | _, _ => true

/-- Count unordered pairs `(i, j)` with `i < j` of segments that overlap on `col`. -/
def segmentPairOverlapCount (col : Nat) : List FragmentData → Nat
  | [] => 0
  | s :: rest =>
    rest.countP (segmentsOverlapOn col s) + segmentPairOverlapCount col rest

/-- Total unordered pairs among `n` segments: `n * (n - 1) / 2`. -/
def totalSegmentPairs (n : Nat) : Nat :=
  (n * (n - 1)) / 2

/-- FragmentData-level clustering quality in basis points (`0..10000`).
Equals `10000` when all segment zone maps on `col` are pairwise disjoint. -/
def clusteringQualityBp (segs : List FragmentData) (col : Nat) : Nat :=
  let total := totalSegmentPairs segs.length
  if total = 0 then 10000
  else
    let overlaps := segmentPairOverlapCount col segs
    ((total - overlaps) * 10000) / total

/-- Physical clustering and ordering quality summary for a column. -/
structure ClusteringStats where
  col : Nat
  orderingQualityBp : Nat
  clusteringQualityBp : Nat
  segmentCount : Nat
  overlappingPairs : Nat
  totalPairs : Nat
  provenance : StatProvenance := {}
  deriving Repr, DecidableEq

/-- Collect both row-level ordering quality and segment-level clustering quality for `col`. -/
def collectClusteringStats (segs : List FragmentData) (col : Nat) (epoch : Nat := 0) :
    ClusteringStats :=
  let rows := concatFragments segs
  let tot := totalSegmentPairs segs.length
  let ov := segmentPairOverlapCount col segs
  { col := col
    orderingQualityBp := orderingQualityBp rows col
    clusteringQualityBp := clusteringQualityBp segs col
    segmentCount := segs.length
    overlappingPairs := ov
    totalPairs := tot
    provenance := { method := .exact, epoch := epoch, stale := false } }

theorem adjacentOrderedPairs_le_count (xs : List Cell) :
    adjacentOrderedPairs xs ≤ adjacentPairCount xs.length := by
  induction xs with
  | nil => simp [adjacentOrderedPairs, adjacentPairCount]
  | cons x rest ih =>
    cases rest with
    | nil => simp [adjacentOrderedPairs, adjacentPairCount]
    | cons y ys =>
      simp only [adjacentOrderedPairs, adjacentPairCount, List.length_cons] at ih ⊢
      split <;> omega

theorem adjacentOrderedPairs_eq_of_pairwise {xs : List Cell}
    (hp : xs.Pairwise (fun a b => statCellLe a b = true)) :
    adjacentOrderedPairs xs = adjacentPairCount xs.length := by
  induction xs with
  | nil => simp [adjacentOrderedPairs, adjacentPairCount]
  | cons x rest ih =>
    cases rest with
    | nil => simp [adjacentOrderedPairs, adjacentPairCount]
    | cons y ys =>
      simp only [List.pairwise_cons] at hp
      have hxy : statCellLe x y = true := hp.1 y (List.mem_cons_self ..)
      have hrec := ih hp.2
      simp only [adjacentOrderedPairs, hxy, ↓reduceIte, adjacentPairCount, List.length_cons] at hrec ⊢
      omega

theorem orderingQualityBp_le_10000 (t : Table) (col : Nat) :
    orderingQualityBp t col ≤ 10000 := by
  unfold orderingQualityBp
  dsimp only
  split
  · exact le_rfl
  · rename_i hne
    have hpos : 0 < adjacentPairCount (nonNullCells t col).length := Nat.pos_of_ne_zero hne
    have hle := adjacentOrderedPairs_le_count (nonNullCells t col)
    have hlt : adjacentOrderedPairs (nonNullCells t col) * 10000 <
        10001 * adjacentPairCount (nonNullCells t col).length := by
      have : adjacentOrderedPairs (nonNullCells t col) * 10000 ≤
          adjacentPairCount (nonNullCells t col).length * 10000 :=
        Nat.mul_le_mul_right 10000 hle
      omega
    have hdiv := (Nat.div_lt_iff_lt_mul hpos).mpr hlt
    omega

theorem orderingQualityBp_sorted_eq_10000 (t : Table) (col : Nat)
    (hp : (nonNullCells t col).Pairwise (fun a b => statCellLe a b = true)) :
    orderingQualityBp t col = 10000 := by
  unfold orderingQualityBp
  dsimp only
  split
  · rfl
  · rename_i hne
    rw [adjacentOrderedPairs_eq_of_pairwise hp]
    exact Nat.mul_div_cancel_left 10000 (Nat.pos_of_ne_zero hne)

private theorem totalSegmentPairs_succ (n : Nat) :
    totalSegmentPairs (n + 1) = n + totalSegmentPairs n := by
  unfold totalSegmentPairs
  have h : (n + 1) * n = 2 * n + n * (n - 1) := by
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one, Nat.two_mul]
      omega
  simp only [Nat.add_sub_cancel]
  have hdiv : (2 * n + n * (n - 1)) / 2 = n + (n * (n - 1)) / 2 := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]
    omega
  rw [h, hdiv]

theorem segmentPairOverlapCount_le_total (col : Nat) (segs : List FragmentData) :
    segmentPairOverlapCount col segs ≤ totalSegmentPairs segs.length := by
  induction segs with
  | nil => simp [segmentPairOverlapCount, totalSegmentPairs]
  | cons s rest ih =>
    simp only [segmentPairOverlapCount, List.length_cons, totalSegmentPairs_succ]
    have hcp : rest.countP (segmentsOverlapOn col s) ≤ rest.length := List.countP_le_length
    omega

theorem clusteringQualityBp_le_10000 (segs : List FragmentData) (col : Nat) :
    clusteringQualityBp segs col ≤ 10000 := by
  unfold clusteringQualityBp
  dsimp only
  split
  · exact le_rfl
  · rename_i hne
    have hpos : 0 < totalSegmentPairs segs.length := Nat.pos_of_ne_zero hne
    have hsub : totalSegmentPairs segs.length - segmentPairOverlapCount col segs ≤
        totalSegmentPairs segs.length := Nat.sub_le _ _
    have hlt : (totalSegmentPairs segs.length - segmentPairOverlapCount col segs) * 10000 <
        10001 * totalSegmentPairs segs.length := by
      have : (totalSegmentPairs segs.length - segmentPairOverlapCount col segs) * 10000 ≤
          totalSegmentPairs segs.length * 10000 := Nat.mul_le_mul_right 10000 hsub
      omega
    have hdiv := (Nat.div_lt_iff_lt_mul hpos).mpr hlt
    omega

theorem clusteringQualityBp_disjoint_eq_10000 (segs : List FragmentData) (col : Nat)
    (hdisj : segmentPairOverlapCount col segs = 0) :
    clusteringQualityBp segs col = 10000 := by
  unfold clusteringQualityBp
  dsimp only
  split
  · rfl
  · rename_i hne
    rw [hdisj, Nat.sub_zero]
    exact Nat.mul_div_cancel_left 10000 (Nat.pos_of_ne_zero hne)

/-!
## #27 Fragmentation & Occupancy
-/

/-- Storage occupancy record for a single physical fragment / segment. -/
structure SegmentOccupancy where
  allocatedBytes : Nat
  liveBytes : Nat
  deadBytes : Nat
  liveRows : Nat
  deadRows : Nat
  deriving Repr, DecidableEq

/-- Live-byte occupancy ratio in basis points (`0..10000`). -/
def SegmentOccupancy.occupancyBp (o : SegmentOccupancy) : Nat :=
  if o.allocatedBytes = 0 then 0
  else min 10000 ((o.liveBytes * 10000) / o.allocatedBytes)

/-- Dead-tuple ratio in basis points (`0..10000`). -/
def SegmentOccupancy.deadTupleRatioBp (o : SegmentOccupancy) : Nat :=
  let total := o.liveRows + o.deadRows
  if total = 0 then 0
  else (o.deadRows * 10000) / total

/-- Unused or dead bytes within the fragment's allocation. -/
def SegmentOccupancy.wastedBytes (o : SegmentOccupancy) : Nat :=
  o.allocatedBytes - o.liveBytes

/-- Table-wide fragmentation and occupancy statistics across physical fragments. -/
structure FragmentationStats where
  fragmentCount : Nat
  totalAllocatedBytes : Nat
  totalLiveBytes : Nat
  totalDeadBytes : Nat
  totalLiveRows : Nat
  totalDeadRows : Nat
  targetFragmentBytes : Nat
  occupancyBp : Nat
  fragmentationBp : Nat
  idealFragmentCount : Nat
  smallFragmentCount : Nat
  provenance : StatProvenance := {}
  deriving Repr, DecidableEq

/-- Collect fragmentation and occupancy statistics across a list of physical fragments. -/
def collectFragmentationStats (frags : List SegmentOccupancy) (targetFragmentBytes : Nat)
    (epoch : Nat := 0) : FragmentationStats :=
  let totAlloc := (frags.map SegmentOccupancy.allocatedBytes).sum
  let totLive := (frags.map SegmentOccupancy.liveBytes).sum
  let totDead := (frags.map SegmentOccupancy.deadBytes).sum
  let totLiveR := (frags.map SegmentOccupancy.liveRows).sum
  let totDeadR := (frags.map SegmentOccupancy.deadRows).sum
  let occ := if totAlloc = 0 then 0 else min 10000 ((totLive * 10000) / totAlloc)
  let fragBp := if totAlloc = 0 then 0 else 10000 - occ
  let ideal :=
    if targetFragmentBytes = 0 then 0
    else (totLive + targetFragmentBytes - 1) / targetFragmentBytes
  let small := frags.countP fun f => f.liveBytes * 2 < targetFragmentBytes
  { fragmentCount := frags.length
    totalAllocatedBytes := totAlloc
    totalLiveBytes := totLive
    totalDeadBytes := totDead
    totalLiveRows := totLiveR
    totalDeadRows := totDeadR
    targetFragmentBytes := targetFragmentBytes
    occupancyBp := occ
    fragmentationBp := fragBp
    idealFragmentCount := ideal
    smallFragmentCount := small
    provenance := { method := .exact, epoch := epoch, stale := false } }

theorem SegmentOccupancy.occupancyBp_le_10000 (o : SegmentOccupancy) :
    o.occupancyBp ≤ 10000 := by
  unfold occupancyBp
  split
  · omega
  · exact Nat.min_le_left _ _

theorem SegmentOccupancy.deadTupleRatioBp_le_10000 (o : SegmentOccupancy) :
    o.deadTupleRatioBp ≤ 10000 := by
  unfold deadTupleRatioBp
  dsimp only
  split
  · omega
  · rename_i hne
    have hpos : 0 < o.liveRows + o.deadRows := Nat.pos_of_ne_zero hne
    have hle : o.deadRows ≤ o.liveRows + o.deadRows := Nat.le_add_left _ _
    have hlt : o.deadRows * 10000 < 10001 * (o.liveRows + o.deadRows) := by
      have : o.deadRows * 10000 ≤ (o.liveRows + o.deadRows) * 10000 :=
        Nat.mul_le_mul_right 10000 hle
      omega
    have hdiv := (Nat.div_lt_iff_lt_mul hpos).mpr hlt
    omega

theorem collectFragmentationStats_occupancy_add_frag (frags : List SegmentOccupancy)
    (target epoch : Nat)
    (hpos : 0 < (collectFragmentationStats frags target epoch).totalAllocatedBytes) :
    let s := collectFragmentationStats frags target epoch
    s.occupancyBp + s.fragmentationBp = 10000 := by
  dsimp only [collectFragmentationStats] at hpos ⊢
  have hne : (frags.map SegmentOccupancy.allocatedBytes).sum ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  have hle : min 10000 (((frags.map SegmentOccupancy.liveBytes).sum * 10000) /
      (frags.map SegmentOccupancy.allocatedBytes).sum) ≤ 10000 := Nat.min_le_left _ _
  omega

theorem collectFragmentationStats_live_le_allocated (frags : List SegmentOccupancy)
    (target epoch : Nat)
    (h : ∀ f ∈ frags, f.liveBytes ≤ f.allocatedBytes) :
    (collectFragmentationStats frags target epoch).totalLiveBytes ≤
    (collectFragmentationStats frags target epoch).totalAllocatedBytes := by
  dsimp only [collectFragmentationStats]
  induction frags with
  | nil => simp
  | cons f rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have hf := h f (List.mem_cons_self ..)
    have hr := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    omega

theorem collectFragmentationStats_ideal_le_actual (frags : List SegmentOccupancy)
    (target epoch : Nat) (ht : 0 < target)
    (h : ∀ f ∈ frags, f.liveBytes ≤ target) :
    (collectFragmentationStats frags target epoch).idealFragmentCount ≤
    (collectFragmentationStats frags target epoch).fragmentCount := by
  dsimp only [collectFragmentationStats]
  have hne : target ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  have hsum : (frags.map SegmentOccupancy.liveBytes).sum ≤ frags.length * target := by
    have := sum_le_length_mul_of_all_le (frags.map SegmentOccupancy.liveBytes) target (by
      intro x hx
      rcases List.mem_map.mp hx with ⟨f, hf, rfl⟩
      exact h f hf)
    simpa [List.length_map] using this
  have hlt : (frags.map SegmentOccupancy.liveBytes).sum + target - 1 <
      (frags.length + 1) * target := by
    have : (frags.length + 1) * target = frags.length * target + target := by
      rw [Nat.add_mul, Nat.one_mul]
    omega
  have hdiv := (Nat.div_lt_iff_lt_mul ht).mpr hlt
  omega

/-!
## #28 Expected Bytes Accessed & #29 Expected Fragments Accessed per Predicate
-/

/-- True when zone-map pruning cannot skip `seg` for predicate `p`. -/
def segmentAccessed (p : Pred) (seg : FragmentData) : Bool :=
  decideFragment seg p != .skip

/-- Number of fragments accessed when scanning `segs` under predicate `p`. -/
def accessedFragments (p : Pred) (segs : List FragmentData) : Nat :=
  (segs.filter (segmentAccessed p)).length

/-- Number of fragments skipped by zone-map pruning under predicate `p`. -/
def prunedFragments (p : Pred) (segs : List FragmentData) : Nat :=
  (segs.filter fun seg => !segmentAccessed p seg).length

/-- Total bytes across all segments in `segs`. -/
def totalSegmentBytes (segs : List FragmentData) : Nat :=
  (segs.map FragmentData.byteSize).sum

/-- Total bytes accessed (non-skipped segments) under predicate `p`. -/
def accessedBytes (p : Pred) (segs : List FragmentData) : Nat :=
  ((segs.filter (segmentAccessed p)).map FragmentData.byteSize).sum

/-- Total bytes skipped by zone-map pruning under predicate `p`. -/
def prunedBytes (p : Pred) (segs : List FragmentData) : Nat :=
  ((segs.filter fun seg => !segmentAccessed p seg).map FragmentData.byteSize).sum

/-- Number of segments containing at least one row satisfying `test p`. -/
def matchingFragments (p : Pred) (segs : List FragmentData) : Nat :=
  (segs.filter fun seg => seg.rows.any (test p)).length

/-- Total bytes of segments containing at least one row satisfying `test p`. -/
def matchingSegmentBytes (p : Pred) (segs : List FragmentData) : Nat :=
  ((segs.filter fun seg => seg.rows.any (test p)).map FragmentData.byteSize).sum

/-- Certified interval estimate for both bytes (#28) and fragments (#29) accessed by a predicate. -/
structure PredicateAccessEstimate where
  bytesInterval : CardInterval
  fragmentsInterval : CardInterval
  totalBytes : Nat
  totalFragments : Nat
  prunedBytes : Nat
  prunedFragments : Nat
  provenance : StatProvenance := {}
  deriving Repr, DecidableEq

/-- Exact zone-map-pruned access estimate for predicate `p` over `segs`. -/
def exactPredicateAccess (p : Pred) (segs : List FragmentData) (epoch : Nat := 0) :
    PredicateAccessEstimate :=
  let accB := accessedBytes p segs
  let accF := accessedFragments p segs
  { bytesInterval := CardInterval.exact accB
    fragmentsInterval := CardInterval.exact accF
    totalBytes := totalSegmentBytes segs
    totalFragments := segs.length
    prunedBytes := prunedBytes p segs
    prunedFragments := prunedFragments p segs
    provenance := { method := .exact, epoch := epoch, stale := false } }

/-- Statistical expected fragments accessed given `totalFrags`, predicate selectivity `selBp`,
and clustering quality `clusterBp` (both in `0..10000`).
- Under perfect clustering (`clusterBp = 10000`), scales with `selBp`.
- Under zero clustering (`clusterBp = 0`) and `selBp > 0`, approaches `totalFrags`. -/
def expectedFragmentsStat (totalFrags selBp clusterBp : Nat) : Nat :=
  let s := min selBp 10000
  let c := min clusterBp 10000
  if totalFrags = 0 || s = 0 then 0
  else
    let effBp := s + ((10000 - s) * (10000 - c)) / 10000
    min totalFrags ((totalFrags * effBp + 9999) / 10000)

/-- Statistical expected bytes accessed given `totalBytes`, predicate selectivity `selBp`,
and clustering quality `clusterBp` (both in `0..10000`). -/
def expectedBytesStat (totalBytes selBp clusterBp : Nat) : Nat :=
  let s := min selBp 10000
  let c := min clusterBp 10000
  if totalBytes = 0 || s = 0 then 0
  else
    let effBp := s + ((10000 - s) * (10000 - c)) / 10000
    min totalBytes ((totalBytes * effBp + 9999) / 10000)

/-- Construct a statistical `PredicateAccessEstimate` with sound wide bounds `[0, est, total]`. -/
def statPredicateAccess (totalBytes totalFrags selBp clusterBp : Nat) (epoch : Nat := 0) :
    PredicateAccessEstimate :=
  let estB := expectedBytesStat totalBytes selBp clusterBp
  let estF := expectedFragmentsStat totalFrags selBp clusterBp
  { bytesInterval := CardInterval.ofBounds 0 estB totalBytes
    fragmentsInterval := CardInterval.ofBounds 0 estF totalFrags
    totalBytes := totalBytes
    totalFragments := totalFrags
    prunedBytes := totalBytes - estB
    prunedFragments := totalFrags - estF
    provenance := { method := .synthetic, epoch := epoch, stale := false } }

/-- Project a `PredicateAccessEstimate` into `ObservedCost` (feeding cost models). -/
def PredicateAccessEstimate.toObservedCost (e : PredicateAccessEstimate) (straggler : Nat := 0) :
    ObservedCost :=
  { readBytes := some e.bytesInterval.estimate
    fragments := e.fragmentsInterval.estimate
    straggler := straggler }

theorem accessedFragments_add_pruned (p : Pred) (segs : List FragmentData) :
    accessedFragments p segs + prunedFragments p segs = segs.length := by
  unfold accessedFragments prunedFragments
  induction segs with
  | nil => simp
  | cons s rest ih =>
    simp only [List.filter_cons, List.length_cons]
    cases segmentAccessed p s <;> simp <;> omega

theorem accessedFragments_le_length (p : Pred) (segs : List FragmentData) :
    accessedFragments p segs ≤ segs.length := by
  have h := accessedFragments_add_pruned p segs
  omega

theorem accessedBytes_add_pruned (p : Pred) (segs : List FragmentData) :
    accessedBytes p segs + prunedBytes p segs = totalSegmentBytes segs := by
  unfold accessedBytes prunedBytes totalSegmentBytes
  induction segs with
  | nil => simp
  | cons s rest ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    cases segmentAccessed p s <;> simp <;> omega

theorem accessedBytes_le_total (p : Pred) (segs : List FragmentData) :
    accessedBytes p segs ≤ totalSegmentBytes segs := by
  have h := accessedBytes_add_pruned p segs
  omega

private theorem segmentAccessed_of_matching_row {p : Pred} {seg : FragmentData}
    (hvalid : seg.Valid) (hmatch : seg.rows.any (test p) = true) :
    segmentAccessed p seg = true := by
  unfold segmentAccessed
  rcases List.any_eq_true.mp hmatch with ⟨r, hr, htest⟩
  have hsound : ∀ (r : Row), r ∈ seg.rows → decideFragment seg p = .skip → test p r = false :=
    fun r hr hskip => decideFragment_skip_sound hvalid hskip hr
  cases hd : decideFragment seg p with
  | skip =>
    have hfalse := hsound r hr hd
    rw [hfalse] at htest
    cases htest
  | acceptAll => rfl
  | residual => rfl

/-- Soundness of fragment access counting (#29): under valid zone maps, no segment
containing a matching row is ever pruned. -/
theorem matchingFragments_le_accessedFragments (p : Pred) (segs : List FragmentData)
    (hvalid : ∀ seg ∈ segs, seg.Valid) :
    matchingFragments p segs ≤ accessedFragments p segs := by
  unfold matchingFragments accessedFragments
  induction segs with
  | nil => simp
  | cons s rest ih =>
    have hs := hvalid s (List.mem_cons_self ..)
    have hrest := ih fun x hx => hvalid x (List.mem_cons_of_mem _ hx)
    simp only [List.filter_cons]
    cases hm : s.rows.any (test p) with
    | false =>
      cases segmentAccessed p s <;> simp <;> omega
    | true =>
      have hacc := segmentAccessed_of_matching_row hs hm
      simp [hacc]
      omega

/-- Soundness of byte access counting (#28): under valid zone maps, `accessedBytes`
always upper-bounds the bytes of all segments containing matching rows. -/
theorem matchingSegmentBytes_le_accessedBytes (p : Pred) (segs : List FragmentData)
    (hvalid : ∀ seg ∈ segs, seg.Valid) :
    matchingSegmentBytes p segs ≤ accessedBytes p segs := by
  unfold matchingSegmentBytes accessedBytes
  induction segs with
  | nil => simp
  | cons s rest ih =>
    have hs := hvalid s (List.mem_cons_self ..)
    have hrest := ih fun x hx => hvalid x (List.mem_cons_of_mem _ hx)
    simp only [List.filter_cons]
    cases hm : s.rows.any (test p) with
    | false =>
      cases segmentAccessed p s <;> simp <;> omega
    | true =>
      have hacc := segmentAccessed_of_matching_row hs hm
      simp [hacc]
      omega

theorem exactPredicateAccess_sound (p : Pred) (segs : List FragmentData) (epoch : Nat) :
    let e := exactPredicateAccess p segs epoch
    e.bytesInterval.WF ∧ e.bytesInterval.Contains (accessedBytes p segs) ∧
    e.fragmentsInterval.WF ∧ e.fragmentsInterval.Contains (accessedFragments p segs) := by
  dsimp only [exactPredicateAccess]
  exact ⟨CardInterval.exact_wf _, CardInterval.exact_contains _,
         CardInterval.exact_wf _, CardInterval.exact_contains _⟩

theorem expectedFragmentsStat_le_total (totalFrags selBp clusterBp : Nat) :
    expectedFragmentsStat totalFrags selBp clusterBp ≤ totalFrags := by
  unfold expectedFragmentsStat
  dsimp only
  split
  · exact Nat.zero_le _
  · exact Nat.min_le_left _ _

theorem expectedBytesStat_le_total (totalBytes selBp clusterBp : Nat) :
    expectedBytesStat totalBytes selBp clusterBp ≤ totalBytes := by
  unfold expectedBytesStat
  dsimp only
  split
  · exact Nat.zero_le _
  · exact Nat.min_le_left _ _

theorem statPredicateAccess_sound (p : Pred) (segs : List FragmentData)
    (selBp clusterBp epoch : Nat) :
    let e := statPredicateAccess (totalSegmentBytes segs) segs.length selBp clusterBp epoch
    e.bytesInterval.WF ∧ e.bytesInterval.Contains (accessedBytes p segs) ∧
    e.fragmentsInterval.WF ∧ e.fragmentsInterval.Contains (accessedFragments p segs) := by
  dsimp only [statPredicateAccess]
  exact ⟨CardInterval.ofBounds_wf _ _ _,
         CardInterval.ofBounds_contains (Nat.zero_le _) (accessedBytes_le_total p segs),
         CardInterval.ofBounds_wf _ _ _,
         CardInterval.ofBounds_contains (Nat.zero_le _) (accessedFragments_le_length p segs)⟩

/-!
## #30 Distribution Imbalance Across Workers
-/

/-- Worker load distribution and straggler/fairness metrics across parallel workers. -/
structure WorkerDistributionStats where
  workerCount : Nat
  totalLoad : Nat
  minLoad : Nat
  maxLoad : Nat
  avgLoad : Nat
  sumSqLoad : Nat
  /-- Peak-to-average imbalance ratio in basis points (`10000` = perfectly balanced). -/
  imbalanceRatioBp : Nat
  /-- Straggler overhead (`maxLoad - avgLoad`), directly usable as `ObservedCost.straggler`. -/
  stragglerOverhead : Nat
  /-- Jain's fairness index `(∑ wᵢ)² / (W · ∑ wᵢ²)` in basis points (`0..10000`). -/
  jainFairnessBp : Nat
  provenance : StatProvenance := {}
  deriving Repr, DecidableEq

/-- Collect worker load imbalance statistics from per-worker loads (rows or bytes). -/
def collectWorkerDistribution (loads : List Nat) (epoch : Nat := 0) :
    WorkerDistributionStats :=
  let w := loads.length
  let tot := loads.sum
  let mn := listMinNat loads
  let mx := listMaxNat loads
  let avg := if w = 0 then 0 else tot / w
  let sq := listSumSqNat loads
  let imb := if tot = 0 then 10000 else (mx * w * 10000) / tot
  let jain :=
    if w = 0 || sq = 0 then 10000
    else (tot * tot * 10000) / (w * sq)
  { workerCount := w
    totalLoad := tot
    minLoad := mn
    maxLoad := mx
    avgLoad := avg
    sumSqLoad := sq
    imbalanceRatioBp := imb
    stragglerOverhead := mx - avg
    jainFairnessBp := jain
    provenance := { method := .exact, epoch := epoch, stale := false } }

/-- Populate `ObservedCost.straggler` from worker distribution imbalance. -/
def WorkerDistributionStats.applyToObservedCost (w : WorkerDistributionStats)
    (oc : ObservedCost) : ObservedCost :=
  { oc with straggler := w.stragglerOverhead }

theorem collectWorkerDistribution_min_le_max (loads : List Nat) (epoch : Nat) :
    (collectWorkerDistribution loads epoch).minLoad ≤
    (collectWorkerDistribution loads epoch).maxLoad :=
  listMinNat_le_listMaxNat loads

theorem collectWorkerDistribution_total_bounds (loads : List Nat) (epoch : Nat) :
    let s := collectWorkerDistribution loads epoch
    s.workerCount * s.minLoad ≤ s.totalLoad ∧ s.totalLoad ≤ s.workerCount * s.maxLoad :=
  ⟨length_mul_listMinNat_le_sum loads, sum_le_length_mul_listMaxNat loads⟩

theorem collectWorkerDistribution_avg_bounds (loads : List Nat) (epoch : Nat)
    (hw : 0 < loads.length) :
    let s := collectWorkerDistribution loads epoch
    s.minLoad ≤ s.avgLoad ∧ s.avgLoad ≤ s.maxLoad := by
  dsimp only [collectWorkerDistribution]
  have hne : loads.length ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  exact ⟨listMinNat_le_avg hw, avg_le_listMaxNat hw⟩

theorem collectWorkerDistribution_imbalance_ge_10000 (loads : List Nat) (epoch : Nat) :
    10000 ≤ (collectWorkerDistribution loads epoch).imbalanceRatioBp := by
  dsimp only [collectWorkerDistribution]
  by_cases htot : loads.sum = 0
  · simp [htot]
  · simp only [htot, ↓reduceIte]
    have hpos : 0 < loads.sum := Nat.pos_of_ne_zero htot
    have hbound : loads.sum ≤ listMaxNat loads * loads.length := by
      simpa [Nat.mul_comm] using sum_le_length_mul_listMaxNat loads
    exact (Nat.le_div_iff_mul_le hpos).mpr (by
      rw [Nat.mul_comm 10000 loads.sum]
      exact Nat.mul_le_mul_right 10000 hbound)

theorem collectWorkerDistribution_imbalance_le_max (loads : List Nat) (epoch : Nat) :
    (collectWorkerDistribution loads epoch).imbalanceRatioBp ≤
    max 10000 (loads.length * 10000) := by
  dsimp only [collectWorkerDistribution]
  by_cases htot : loads.sum = 0
  · simp [htot]
  · simp only [htot, ↓reduceIte]
    have hpos : 0 < loads.sum := Nat.pos_of_ne_zero htot
    have hmx_le_tot : listMaxNat loads ≤ loads.sum := by
      cases loads with
      | nil => simp [listMaxNat]
      | cons a rest =>
        have hmem_max : ∀ (bs : List Nat) (init : Nat),
            bs.foldl max init = init ∨ bs.foldl max init ∈ bs := by
          intro bs
          induction bs with
          | nil => intro init; left; rfl
          | cons c cs ih =>
            intro init
            simp only [List.foldl_cons]
            rcases ih (max init c) with heq | hmem
            · rw [heq]
              by_cases hic : init ≤ c
              · right; rw [Nat.max_eq_right hic]; exact List.mem_cons_self ..
              · left; rw [Nat.max_eq_left (Nat.le_of_not_le hic)]
            · right; exact List.mem_cons_of_mem _ hmem
        have hmem : listMaxNat (a :: rest) ∈ a :: rest := by
          unfold listMaxNat
          simp only [List.foldl_cons, Nat.max_eq_right (Nat.zero_le a)]
          rcases hmem_max rest a with heq | hmem
          · rw [heq]; exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ hmem
        exact list_le_sum_of_mem hmem
    have hdiv : (listMaxNat loads * loads.length * 10000) / loads.sum ≤ loads.length * 10000 := by
      have hmul : listMaxNat loads * loads.length * 10000 ≤
          loads.sum * (loads.length * 10000) := by
        calc listMaxNat loads * loads.length * 10000
            = listMaxNat loads * (loads.length * 10000) := Nat.mul_assoc _ _ _
          _ ≤ loads.sum * (loads.length * 10000) := Nat.mul_le_mul_right _ hmx_le_tot
      have hlt : listMaxNat loads * loads.length * 10000 <
          (loads.length * 10000 + 1) * loads.sum := by
        have : (loads.length * 10000 + 1) * loads.sum =
            loads.sum * (loads.length * 10000) + loads.sum := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (loads.length * 10000) loads.sum]
        omega
      have hd := (Nat.div_lt_iff_lt_mul hpos).mpr hlt
      omega
    exact le_trans hdiv (Nat.le_max_right _ _)

theorem collectWorkerDistribution_cauchy_schwarz (loads : List Nat) (epoch : Nat) :
    let s := collectWorkerDistribution loads epoch
    s.totalLoad * s.totalLoad ≤ s.workerCount * s.sumSqLoad :=
  sq_sum_le_length_mul_sumSq loads

theorem collectWorkerDistribution_jainFairness_le_10000 (loads : List Nat) (epoch : Nat) :
    (collectWorkerDistribution loads epoch).jainFairnessBp ≤ 10000 := by
  dsimp only [collectWorkerDistribution]
  split
  · exact le_rfl
  · rename_i hne
    simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hne
    have hw : 0 < loads.length := by
      by_contra h0; push_neg at h0
      have hz : loads.length = 0 := by omega
      simp [hz] at hne
    have hsq : 0 < listSumSqNat loads := by
      by_contra h0; push_neg at h0
      have hz : listSumSqNat loads = 0 := by omega
      simp [hz] at hne
    have hden : 0 < loads.length * listSumSqNat loads := Nat.mul_pos hw hsq
    have hcs := sq_sum_le_length_mul_sumSq loads
    have hlt : loads.sum * loads.sum * 10000 < 10001 * (loads.length * listSumSqNat loads) := by
      have : loads.sum * loads.sum * 10000 ≤ (loads.length * listSumSqNat loads) * 10000 :=
        Nat.mul_le_mul_right 10000 hcs
      omega
    have hdiv := (Nat.div_lt_iff_lt_mul hden).mpr hlt
    omega

private theorem listMinNat_replicate {k c : Nat} (hk : 0 < k) :
    listMinNat (List.replicate k c) = c := by
  cases k with
  | zero => omega
  | succ m =>
    unfold listMinNat
    simp only [List.replicate_succ]
    clear hk
    induction m with
    | zero => simp
    | succ m' ih =>
      simp only [List.replicate_succ, List.foldl_cons, Nat.min_self]
      exact ih

private theorem listMaxNat_replicate {k c : Nat} (hk : 0 < k) :
    listMaxNat (List.replicate k c) = c := by
  cases k with
  | zero => omega
  | succ m =>
    unfold listMaxNat
    simp only [List.replicate_succ, List.foldl_cons, Nat.max_eq_right (Nat.zero_le c)]
    clear hk
    induction m with
    | zero => simp
    | succ m' ih =>
      simp only [List.replicate_succ, List.foldl_cons, Nat.max_self]
      exact ih

private theorem sum_replicate (k c : Nat) :
    (List.replicate k c).sum = k * c := by
  induction k with
  | zero => simp
  | succ m ih =>
    simp only [List.replicate_succ, List.sum_cons, ih, Nat.add_mul, Nat.one_mul]
    omega

private theorem listSumSqNat_replicate (k c : Nat) :
    listSumSqNat (List.replicate k c) = k * (c * c) := by
  unfold listSumSqNat
  rw [List.map_replicate, sum_replicate]

/-- Perfectly balanced uniform worker load achieves `stragglerOverhead = 0`,
`imbalanceRatioBp = 10000`, and `jainFairnessBp = 10000`. -/
theorem collectWorkerDistribution_uniform_balanced {k c : Nat} (hk : 0 < k) (hc : 0 < c)
    (epoch : Nat) :
    let s := collectWorkerDistribution (List.replicate k c) epoch
    s.minLoad = c ∧ s.maxLoad = c ∧ s.avgLoad = c ∧
    s.stragglerOverhead = 0 ∧ s.imbalanceRatioBp = 10000 ∧ s.jainFairnessBp = 10000 := by
  dsimp only [collectWorkerDistribution]
  have hlen : (List.replicate k c).length = k := List.length_replicate ..
  have hsum : (List.replicate k c).sum = k * c := sum_replicate k c
  have hmin : listMinNat (List.replicate k c) = c := listMinNat_replicate hk
  have hmax : listMaxNat (List.replicate k c) = c := listMaxNat_replicate hk
  have hsq : listSumSqNat (List.replicate k c) = k * (c * c) := listSumSqNat_replicate k c
  have hk_ne : k ≠ 0 := by omega
  have hkc_pos : 0 < k * c := Nat.mul_pos hk hc
  have hkc_ne : k * c ≠ 0 := by omega
  have hsq_pos : 0 < k * (c * c) := Nat.mul_pos hk (Nat.mul_pos hc hc)
  have hsq_ne : k * (c * c) ≠ 0 := by omega
  rw [hlen, hsum, hmin, hmax, hsq]
  simp only [hk_ne, hkc_ne, hsq_ne, ↓reduceIte, beq_iff_eq, Bool.or_self]
  have havg : (k * c) / k = c := Nat.mul_div_cancel_left c hk
  have himb : (c * k * 10000) / (k * c) = 10000 := by
    rw [Nat.mul_comm c k]
    exact Nat.mul_div_cancel_left 10000 hkc_pos
  have hjain : (k * c * (k * c) * 10000) / (k * (k * (c * c))) = 10000 := by
    have heq : k * c * (k * c) = k * (k * (c * c)) := by
      simp only [Nat.mul_assoc, Nat.mul_left_comm]
    rw [heq]
    exact Nat.mul_div_cancel_left 10000 (Nat.mul_pos hk hsq_pos)
  exact ⟨rfl, rfl, havg, by rw [havg]; exact Nat.sub_self c, himb, hjain⟩

/-!
## Unified Physical Table Profile
-/

/-- Complete physical storage profile for a table, unifying statistics #23–#30
and integrating with `PlanStats` and `ObservedCost`. -/
structure PhysicalTableProfile where
  name : String
  varWidthColumns : Nat → VarWidthDistribution
  widthSummary : TableWidthSummary
  compressionColumns : List ColumnCompressionStats
  clusteringColumns : Nat → ClusteringStats
  fragmentation : FragmentationStats
  workerDistribution : WorkerDistributionStats
  provenance : StatProvenance := {}

/-- Enrich a `PlanStats` node with physical row width, predicate access estimates,
and worker straggler overhead. -/
def PhysicalTableProfile.applyToPlanStats (p : PhysicalTableProfile)
    (access : PredicateAccessEstimate) (ps : PlanStats) : PlanStats :=
  let ps1 := p.widthSummary.applyToPlanStats ps
  { ps1 with observed := access.toObservedCost p.workerDistribution.stragglerOverhead }

theorem PhysicalTableProfile.applyToPlanStats_fields (p : PhysicalTableProfile)
    (access : PredicateAccessEstimate) (ps : PlanStats) :
    let ps' := p.applyToPlanStats access ps
    ps'.rowBytes = some p.widthSummary.avgDecodedRowBytes ∧
    ps'.observed.readBytes = some access.bytesInterval.estimate ∧
    ps'.observed.fragments = access.fragmentsInterval.estimate ∧
    ps'.observed.straggler = p.workerDistribution.stragglerOverhead := by
  simp [PhysicalTableProfile.applyToPlanStats, TableWidthSummary.applyToPlanStats,
        PredicateAccessEstimate.toObservedCost]

end SummonDB.Statistics
