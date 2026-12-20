import SummonDB.Statistics.Relationships
import SummonDB.Statistics.Extended
import SummonDB.Statistics.Profile
import SummonDB.Statistics.Cardinality

namespace SummonDB.Statistics

/-!
# Extended Join & Relationship Statistics (#7–#14)

Reuses `SummonDB.Statistics.{Relationships,Extended,Profile,Cardinality}` to provide
formalized statistics and certified soundness/bound theorems for:
- #7 Cross-relation key overlap
- #8 Join fanout distributions (conditional & percentile)
- #9 Foreign-key coverage ratios
- #10 Unmatched row frequencies
- #11 Conditional join selectivity after filters
- #12 Cross-relation heavy-hitter alignment
- #13 Multi-hop relationship cardinality propagation
- #14 Many-to-many expansion factors
-/

/-!
## Shared Helper Lemmas
-/

private theorem freqLookup_pos_iff_mem_keys {α : Type} [DecidableEq α]
    {fs : List (α × Nat)} (hpos : ∀ p ∈ fs, 0 < p.2) (x : α) :
    0 < freqLookup fs x ↔ x ∈ fs.map Prod.fst := by
  induction fs with
  | nil => simp [freqLookup]
  | cons p rest ih =>
    rcases p with ⟨k, c⟩
    have hc : 0 < c := hpos (k, c) (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, 0 < q.2 := fun q hq => hpos q (List.mem_cons_of_mem _ hq)
    by_cases h : k = x
    · subst h
      simp [freqLookup, hc]
    · simp only [freqLookup, h, ↓reduceIte, List.map_cons, List.mem_cons, Ne.symm h, false_or]
      exact ih hrest

private theorem freqLookup_eq_zero_of_not_mem {α : Type} [DecidableEq α]
    {fs : List (α × Nat)} {x : α} (h : x ∉ fs.map Prod.fst) : freqLookup fs x = 0 := by
  induction fs with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp [freqLookup, Ne.symm h.1, ih h.2]

private theorem freqLookup_filter_le {α : Type} [DecidableEq α]
    {fs : List (α × Nat)} (hnd : (fs.map Prod.fst).Nodup)
    (pred : α × Nat → Bool) (x : α) :
    freqLookup (fs.filter pred) x ≤ freqLookup fs x := by
  induction fs with
  | nil => simp [freqLookup]
  | cons p rest ih =>
    rcases p with ⟨k, c⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.filter_cons]
    by_cases hkx : k = x
    · subst hkx
      cases hp : pred (k, c)
      · simp only [Bool.false_eq_true, ↓reduceIte, freqLookup]
        have hnotmem : k ∉ (rest.filter pred).map Prod.fst := by
          intro hm
          rcases List.mem_map.mp hm with ⟨q, hq, hqk⟩
          apply hnd.1
          exact List.mem_map.mpr ⟨q, (List.mem_filter.mp hq).1, hqk⟩
        rw [freqLookup_eq_zero_of_not_mem hnotmem]
        exact Nat.zero_le c
      · simp [freqLookup]
    · cases pred (k, c)
      · simp only [Bool.false_eq_true, ↓reduceIte, freqLookup, hkx]
        exact ih hnd.2
      · simp only [↓reduceIte, freqLookup, hkx]
        exact ih hnd.2

private theorem freqInnerProduct_filter_le {α : Type} [DecidableEq α]
    {a b : List (α × Nat)} (hndb : (b.map Prod.fst).Nodup)
    (pa pb : α × Nat → Bool) :
    freqInnerProduct (a.filter pa) (b.filter pb) ≤ freqInnerProduct a b := by
  induction a with
  | nil => simp [freqInnerProduct]
  | cons p rest ih =>
    simp only [List.filter_cons, freqInnerProduct, List.map_cons, List.sum_cons] at ih ⊢
    cases pa p
    · simp only [Bool.false_eq_true, ↓reduceIte]
      omega
    · simp only [↓reduceIte, List.map_cons, List.sum_cons]
      have hle := Nat.mul_le_mul_left p.2 (freqLookup_filter_le hndb pb p.1)
      omega

private theorem count_map_sum_comm {α : Type} [DecidableEq α] (xs ys : List α) :
    (xs.map fun x => ys.count x).sum = (ys.map fun y => xs.count y).sum := by
  induction xs with
  | nil =>
    simp only [List.map_nil, List.sum_nil, List.count_nil]
    induction ys with
    | nil => rfl
    | cons _ _ ih =>
      simp only [List.map_cons, List.sum_cons, Nat.zero_add]
      exact ih
  | cons x rest ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    clear ih
    induction ys with
    | nil => simp
    | cons y ys ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [List.count_cons, List.count_cons]
      by_cases h : x = y
      · subst h
        simp only [beq_self_eq_true, ↓reduceIte]
        omega
      · have hne : y ≠ x := Ne.symm h
        simp only [beq_iff_eq, h, hne, ↓reduceIte]
        omega

/-- Inner product of two collected frequency tables is commutative. -/
theorem freqInnerProduct_collectFreqs_comm (l r : Table) (i j : Nat) :
    freqInnerProduct (collectFreqs l i) (collectFreqs r j) =
      freqInnerProduct (collectFreqs r j) (collectFreqs l i) := by
  have h1 : freqInnerProduct (collectFreqs l i) (collectFreqs r j) =
      ((nonNullCells l i).map fun x => (nonNullCells r j).count x).sum := by
    unfold freqInnerProduct collectFreqs
    rw [← sum_map_eq_sum_buildFreqTable]
    congr 1
    apply List.map_congr_left
    intro x _
    exact freqLookup_buildFreqTable (nonNullCells r j) x
  have h2 : freqInnerProduct (collectFreqs r j) (collectFreqs l i) =
      ((nonNullCells r j).map fun y => (nonNullCells l i).count y).sum := by
    unfold freqInnerProduct collectFreqs
    rw [← sum_map_eq_sum_buildFreqTable]
    congr 1
    apply List.map_congr_left
    intro y _
    exact freqLookup_buildFreqTable (nonNullCells l i) y
  rw [h1, h2]
  exact count_map_sum_comm (nonNullCells l i) (nonNullCells r j)

private theorem div_mul_bp_le {n d : Nat} (h : n ≤ d) :
    (if d = 0 then 0 else (n * 10000) / d) ≤ 10000 := by
  split
  · exact Nat.zero_le _
  · exact Nat.div_le_of_le_mul (Nat.mul_le_mul_right 10000 h)

private theorem ratio_bounds_of_le {n d : Nat} {q : ℚ}
    (hle : n ≤ d) (hr : ratio? n d = some q) :
    0 ≤ q ∧ q ≤ 1 := by
  unfold ratio? at hr
  split at hr
  · cases hr
  · next hd =>
    injection hr with hq
    subst hq
    have hd_pos : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
    have hn_le : (n : ℚ) ≤ (d : ℚ) := Nat.cast_le.mpr hle
    constructor
    · exact div_nonneg (Nat.cast_nonneg n) (le_of_lt hd_pos)
    · calc
        (n : ℚ) / (d : ℚ) ≤ (d : ℚ) / (d : ℚ) :=
          div_le_div_of_nonneg_right hn_le (le_of_lt hd_pos)
        _ = 1 := div_self (ne_of_gt hd_pos)

private theorem sublist_count_le {α : Type} [DecidableEq α] {xs ys : List α}
    (h : xs.Sublist ys) (x : α) : xs.count x ≤ ys.count x := by
  induction h with
  | slnil => exact le_rfl
  | cons a _ ih =>
    simp only [List.count_cons]
    omega
  | cons₂ a _ ih =>
    simp only [List.count_cons]
    omega

private theorem collectFreqs_filter_lookup_le (t : Table) (p : Pred) (col : Nat) (x : Cell) :
    freqLookup (collectFreqs (t.filter (test p)) col) x ≤ freqLookup (collectFreqs t col) x := by
  rw [collectFreqs_lookup, collectFreqs_lookup]
  split
  · exact le_rfl
  · exact sublist_count_le ((List.filter_sublist).map _) x

private theorem freqInnerProduct_filter_left_le (l r : Table) (pl : Pred) (i j : Nat) :
    freqInnerProduct (collectFreqs (l.filter (test pl)) i) (collectFreqs r j) ≤
      freqInnerProduct (collectFreqs l i) (collectFreqs r j) := by
  rw [freqInnerProduct_collectFreqs_comm (l.filter (test pl)) r i j,
    freqInnerProduct_collectFreqs_comm l r i j]
  unfold freqInnerProduct
  have hstep : ∀ fs : List (Cell × Nat),
      (fs.map fun p => p.2 * freqLookup (collectFreqs (l.filter (test pl)) i) p.1).sum ≤
      (fs.map fun p => p.2 * freqLookup (collectFreqs l i) p.1).sum := by
    intro fs
    induction fs with
    | nil => simp
    | cons q rest ih =>
      simp only [List.map_cons, List.sum_cons]
      have hq := Nat.mul_le_mul_left q.2 (collectFreqs_filter_lookup_le l pl i q.1)
      omega
  exact hstep _

private theorem freqInnerProduct_filter_tables_le (l r : Table) (pl pr : Pred) (i j : Nat) :
    freqInnerProduct (collectFreqs (l.filter (test pl)) i) (collectFreqs (r.filter (test pr)) j) ≤
      freqInnerProduct (collectFreqs l i) (collectFreqs r j) := by
  have h1 :
      freqInnerProduct (collectFreqs (l.filter (test pl)) i) (collectFreqs (r.filter (test pr)) j) ≤
      freqInnerProduct (collectFreqs (l.filter (test pl)) i) (collectFreqs r j) := by
    unfold freqInnerProduct
    have hstep : ∀ fs : List (Cell × Nat),
        (fs.map fun p => p.2 * freqLookup (collectFreqs (r.filter (test pr)) j) p.1).sum ≤
        (fs.map fun p => p.2 * freqLookup (collectFreqs r j) p.1).sum := by
      intro fs
      induction fs with
      | nil => simp
      | cons q rest ih =>
        simp only [List.map_cons, List.sum_cons]
        have hq := Nat.mul_le_mul_left q.2 (collectFreqs_filter_lookup_le r pr j q.1)
        omega
    exact hstep _
  exact le_trans h1 (freqInnerProduct_filter_left_le l r pl i j)

/-!
## #7 Cross-Relation Key Overlap
-/

/-- Cross-relation key overlap summary between two join columns. -/
structure KeyOverlapSummary where
  leftNDV : Nat
  rightNDV : Nat
  overlapKeys : Nat
  unionKeys : Nat
  jaccardBp : Nat
  leftContainmentBp : Nat
  rightContainmentBp : Nat
  deriving Repr, DecidableEq

/-- Compute cross-relation key overlap statistics between `l.i` and `r.j`. -/
def crossRelationKeyOverlap (l r : Table) (i j : Nat) : KeyOverlapSummary :=
  let a := collectFreqs l i
  let b := collectFreqs r j
  let lNdv := a.length
  let rNdv := b.length
  let ov := keyOverlap a b
  let un := lNdv + rNdv - ov
  { leftNDV := lNdv
    rightNDV := rNdv
    overlapKeys := ov
    unionKeys := un
    jaccardBp := if un = 0 then 0 else (ov * 10000) / un
    leftContainmentBp := if lNdv = 0 then 0 else (ov * 10000) / lNdv
    rightContainmentBp := if rNdv = 0 then 0 else (ov * 10000) / rNdv }

theorem keyOverlap_le_left {α : Type} [DecidableEq α] (a b : List (α × Nat)) :
    keyOverlap a b ≤ a.length :=
  List.length_filter_le _ _

theorem keyOverlap_comm {α : Type} [DecidableEq α] {a b : List (α × Nat)}
    (hnda : (a.map Prod.fst).Nodup) (hndb : (b.map Prod.fst).Nodup)
    (hposa : ∀ p ∈ a, 0 < p.2) (hposb : ∀ p ∈ b, 0 < p.2) :
    keyOverlap a b = keyOverlap b a := by
  unfold keyOverlap
  have hlena : (a.filter fun e => freqLookup b e.1 > 0).length =
      ((a.filter fun e => freqLookup b e.1 > 0).map Prod.fst).length := by simp
  have hlenb : (b.filter fun e => freqLookup a e.1 > 0).length =
      ((b.filter fun e => freqLookup a e.1 > 0).map Prod.fst).length := by simp
  rw [hlena, hlenb]
  have hnd1 : ((a.filter fun e => freqLookup b e.1 > 0).map Prod.fst).Nodup :=
    hnda.sublist ((List.filter_sublist).map Prod.fst)
  have hnd2 : ((b.filter fun e => freqLookup a e.1 > 0).map Prod.fst).Nodup :=
    hndb.sublist ((List.filter_sublist).map Prod.fst)
  have hperm : ((a.filter fun e => freqLookup b e.1 > 0).map Prod.fst).Perm
      ((b.filter fun e => freqLookup a e.1 > 0).map Prod.fst) := by
    rw [List.perm_ext_iff_of_nodup hnd1 hnd2]
    intro x
    constructor
    · intro hx
      rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
      rcases List.mem_filter.mp hp with ⟨hpa, hpos⟩
      have hxb : p.1 ∈ b.map Prod.fst :=
        (freqLookup_pos_iff_mem_keys hposb p.1).mp (by simpa using hpos)
      rcases List.mem_map.mp hxb with ⟨q, hqb, hqp⟩
      refine List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨hqb, ?_⟩, hqp⟩
      have hxa : q.1 ∈ a.map Prod.fst := by
        rw [hqp]
        exact List.mem_map.mpr ⟨p, hpa, rfl⟩
      have hgt : 0 < freqLookup a q.1 := (freqLookup_pos_iff_mem_keys hposa q.1).mpr hxa
      simpa using hgt
    · intro hx
      rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
      rcases List.mem_filter.mp hq with ⟨hqb, hpos⟩
      have hxa : q.1 ∈ a.map Prod.fst :=
        (freqLookup_pos_iff_mem_keys hposa q.1).mp (by simpa using hpos)
      rcases List.mem_map.mp hxa with ⟨p, hpa, hpq⟩
      refine List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hpa, ?_⟩, hpq⟩
      have hxb : p.1 ∈ b.map Prod.fst := by
        rw [hpq]
        exact List.mem_map.mpr ⟨q, hqb, rfl⟩
      have hgt : 0 < freqLookup b p.1 := (freqLookup_pos_iff_mem_keys hposb p.1).mpr hxb
      simpa using hgt
  exact hperm.length_eq

theorem keyOverlap_le_min_collectFreqs (l r : Table) (i j : Nat) :
    keyOverlap (collectFreqs l i) (collectFreqs r j) ≤
      min (nonNullNDV l i) (nonNullNDV r j) := by
  apply Nat.le_min.mpr
  constructor
  · exact keyOverlap_le_left _ _
  · rw [keyOverlap_comm (collectFreqs_nodup l i) (collectFreqs_nodup r j)
      (collectFreqs_pos l i) (collectFreqs_pos r j)]
    exact keyOverlap_le_left _ _

theorem crossRelationKeyOverlap_bounds (l r : Table) (i j : Nat) :
    let s := crossRelationKeyOverlap l r i j
    s.overlapKeys ≤ min s.leftNDV s.rightNDV ∧
    s.jaccardBp ≤ 10000 ∧
    s.leftContainmentBp ≤ 10000 ∧
    s.rightContainmentBp ≤ 10000 := by
  dsimp only [crossRelationKeyOverlap]
  have hov : keyOverlap (collectFreqs l i) (collectFreqs r j) ≤
      min (collectFreqs l i).length (collectFreqs r j).length :=
    keyOverlap_le_min_collectFreqs l r i j
  have hleL : keyOverlap (collectFreqs l i) (collectFreqs r j) ≤ (collectFreqs l i).length :=
    le_trans hov (Nat.min_le_left _ _)
  have hleR : keyOverlap (collectFreqs l i) (collectFreqs r j) ≤ (collectFreqs r j).length :=
    le_trans hov (Nat.min_le_right _ _)
  have hleU : keyOverlap (collectFreqs l i) (collectFreqs r j) ≤
      (collectFreqs l i).length + (collectFreqs r j).length -
        keyOverlap (collectFreqs l i) (collectFreqs r j) := by omega
  exact ⟨hov, div_mul_bp_le hleU, div_mul_bp_le hleL, div_mul_bp_le hleR⟩

theorem keyOverlap_zero_implies_innerProduct_zero {α : Type} [DecidableEq α]
    {a b : List (α × Nat)} (h : keyOverlap a b = 0) :
    freqInnerProduct a b = 0 := by
  apply freqInnerProduct_disjoint
  intro p hp
  by_contra hne
  have hpos : 0 < freqLookup b p.1 := Nat.pos_of_ne_zero hne
  have hmem : p ∈ a.filter (fun e => decide (freqLookup b e.1 > 0)) :=
    List.mem_filter.mpr ⟨hp, by simpa using hpos⟩
  have hlen : 0 < (a.filter (fun e => decide (freqLookup b e.1 > 0))).length :=
    List.length_pos_of_mem hmem
  unfold keyOverlap at h
  omega

theorem crossRelationKeyOverlap_eq_joinSummary (l r : Table) (i j : Nat) :
    (crossRelationKeyOverlap l r i j).overlapKeys = (joinSummary l r i j).commonKeys := rfl

/-!
## #8 Join Fanout Distributions (Conditional & Percentile)
-/

/-- Per-probe-row fanout sequence (NULL probe keys have fanout `0`). -/
def fanoutValues (l r : Table) (i j : Nat) : List Nat :=
  (columnCells l i).map (freqLookup (collectFreqs r j))

/-- Conditional per-probe-row fanout sequence after filtering left rows by `p`. -/
def conditionalFanoutValues (l r : Table) (p : Pred) (i j : Nat) : List Nat :=
  fanoutValues (l.filter (test p)) r i j

/-- Empirical percentile of a `List Nat` at `pBp` basis points (`0..10000`). -/
def fanoutPercentile (vals : List Nat) (pBp : Nat) : Nat :=
  let sorted := vals.mergeSort (· ≤ ·)
  if sorted.length = 0 then 0
  else
    let idx := (min 10000 pBp * (sorted.length - 1)) / 10000
    sorted.getD idx 0

/-- Join fanout distribution summary with histogram, mean, and percentiles. -/
structure FanoutDistribution where
  histogram : List (Nat × Nat)
  probeCount : Nat
  totalPairs : Nat
  meanFanout? : Option ℚ
  p50 : Nat
  p90 : Nat
  p99 : Nat
  maxFanout : Nat
  deriving Repr, DecidableEq

/-- Build a `FanoutDistribution` from a raw list of per-row fanouts. -/
def buildFanoutDistribution (vals : List Nat) : FanoutDistribution :=
  let total := vals.sum
  { histogram := buildFreqTable vals
    probeCount := vals.length
    totalPairs := total
    meanFanout? := ratio? total vals.length
    p50 := fanoutPercentile vals 5000
    p90 := fanoutPercentile vals 9000
    p99 := fanoutPercentile vals 9900
    maxFanout := fanoutPercentile vals 10000 }

/-- Unconditional join fanout distribution for `l.i = r.j`. -/
def joinFanoutDistribution (l r : Table) (i j : Nat) : FanoutDistribution :=
  buildFanoutDistribution (fanoutValues l r i j)

/-- Conditional join fanout distribution for `l.i = r.j` restricted to left rows satisfying `p`. -/
def conditionalJoinFanout (l r : Table) (p : Pred) (i j : Nat) : FanoutDistribution :=
  buildFanoutDistribution (conditionalFanoutValues l r p i j)

theorem fanoutValues_sum_eq_innerProduct (l r : Table) (i j : Nat) :
    (fanoutValues l r i j).sum = freqInnerProduct (collectFreqs l i) (collectFreqs r j) := by
  unfold fanoutValues freqInnerProduct
  set b := collectFreqs r j
  have hnull : freqLookup b .null = 0 := by
    have := collectFreqs_lookup r j .null
    simpa [b] using this
  unfold collectFreqs
  rw [← sum_map_eq_sum_buildFreqTable]
  unfold nonNullCells
  induction (columnCells l i) with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons, List.filter_cons, List.sum_cons]
    by_cases hc : c = .null
    · simp [hc, hnull, ih]
    · have hne : (c != .null) = true := by simp [hc]
      simp [hne, ih]

theorem joinFanoutDistribution_totalPairs_exact (l r : Table) (w i j : Nat)
    (hw : ∀ a ∈ l, a.length = w) (hi : i < w) :
    (joinFanoutDistribution l r i j).totalPairs =
      (joinRows .inner (.eq (.col i) (.col (w + j))) l r).length := by
  dsimp only [joinFanoutDistribution, buildFanoutDistribution]
  rw [fanoutValues_sum_eq_innerProduct, inner_equijoin_length l r w i j hw hi]

private theorem pairwise_le_getElem {xs : List Nat} (hp : xs.Pairwise (· ≤ ·))
    {i j : Nat} (hi : i < xs.length) (hj : j < xs.length) (hij : i ≤ j) :
    xs[i] ≤ xs[j] := by
  rcases Nat.eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp hp i j hi hj hlt

private theorem sorted_mergeSort_pairwise (vals : List Nat) :
    (vals.mergeSort (· ≤ ·)).Pairwise (· ≤ ·) := by
  have h := List.sorted_mergeSort (le := fun a b : Nat => decide (a ≤ b))
    (fun a b c hab hbc => by simp only [decide_eq_true_eq] at hab hbc ⊢; omega)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
    vals
  exact h.imp (fun hab => by simpa using hab)

theorem fanoutPercentile_mono (vals : List Nat) {p1 p2 : Nat} (hp : p1 ≤ p2) :
    fanoutPercentile vals p1 ≤ fanoutPercentile vals p2 := by
  unfold fanoutPercentile
  dsimp only
  split
  · exact le_rfl
  · next hne =>
    set sorted := vals.mergeSort (· ≤ ·)
    have hpos : 0 < sorted.length := Nat.pos_of_ne_zero hne
    set i1 := (min 10000 p1 * (sorted.length - 1)) / 10000
    set i2 := (min 10000 p2 * (sorted.length - 1)) / 10000
    have hi1_le_i2 : i1 ≤ i2 := by
      apply Nat.div_le_div_right
      apply Nat.mul_le_mul_right
      omega
    have hi2_le : i2 ≤ sorted.length - 1 := by
      apply Nat.div_le_of_le_mul
      exact Nat.mul_le_mul_right (sorted.length - 1) (Nat.min_le_left _ _)
    have hi1_lt : i1 < sorted.length := by omega
    have hi2_lt : i2 < sorted.length := by omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1_lt,
      List.getElem?_eq_getElem hi2_lt, Option.getD_some]
    exact pairwise_le_getElem (sorted_mergeSort_pairwise vals) hi1_lt hi2_lt hi1_le_i2

theorem fanoutDistribution_percentiles_ordered (vals : List Nat) :
    let d := buildFanoutDistribution vals
    d.p50 ≤ d.p90 ∧ d.p90 ≤ d.p99 ∧ d.p99 ≤ d.maxFanout := by
  dsimp only [buildFanoutDistribution]
  exact ⟨fanoutPercentile_mono vals (by decide),
    fanoutPercentile_mono vals (by decide),
    fanoutPercentile_mono vals (by decide)⟩

theorem fanoutPercentile_le_maxFreq (l r : Table) (i j pBp : Nat) :
    fanoutPercentile (fanoutValues l r i j) pBp ≤ maxFreq (collectFreqs r j) := by
  unfold fanoutPercentile
  dsimp only
  split
  · exact Nat.zero_le _
  · next hne =>
    set sorted := (fanoutValues l r i j).mergeSort (· ≤ ·)
    have hpos : 0 < sorted.length := Nat.pos_of_ne_zero hne
    set idx := (min 10000 pBp * (sorted.length - 1)) / 10000
    have hidx_le : idx ≤ sorted.length - 1 := by
      apply Nat.div_le_of_le_mul
      exact Nat.mul_le_mul_right (sorted.length - 1) (Nat.min_le_left _ _)
    have hidx_lt : idx < sorted.length := by omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt, Option.getD_some]
    have hmem_sorted : sorted[idx] ∈ sorted := List.getElem_mem hidx_lt
    have hmem_vals : sorted[idx] ∈ fanoutValues l r i j :=
      (List.mergeSort_perm (fanoutValues l r i j) _).subset hmem_sorted
    rcases List.mem_map.mp hmem_vals with ⟨c, _, hc⟩
    rw [← hc]
    exact freqLookup_le_maxFreq (collectFreqs r j) c

theorem conditionalJoinFanout_le_unconditional (l r : Table) (p : Pred) (i j : Nat) :
    (conditionalJoinFanout l r p i j).probeCount ≤ (joinFanoutDistribution l r i j).probeCount ∧
    (conditionalJoinFanout l r p i j).totalPairs ≤ (joinFanoutDistribution l r i j).totalPairs := by
  dsimp only [conditionalJoinFanout, joinFanoutDistribution, buildFanoutDistribution,
    conditionalFanoutValues]
  constructor
  · simp only [fanoutValues, columnCells, List.length_map]
    exact List.length_filter_le _ _
  · rw [fanoutValues_sum_eq_innerProduct, fanoutValues_sum_eq_innerProduct]
    exact freqInnerProduct_filter_left_le l r p i j

/-!
## #9 Foreign-Key Coverage Ratios
-/

/-- Foreign-key coverage and referential integrity report for `l.i → r.j`. -/
structure FKCoverageReport where
  fkRows : Nat
  fkNonNullRows : Nat
  fkNullRows : Nat
  matchedRows : Nat
  nonNullCoverage? : Option ℚ
  totalRowCoverage? : Option ℚ
  nonNullCoverageBp : Nat
  distinctKeyCoverageBp : Nat
  isReferentiallyIntact : Bool
  deriving Repr, DecidableEq

/-- Compute foreign-key coverage ratios for `l.i` referencing `r.j`. -/
def fkCoverageReport (l r : Table) (i j : Nat) : FKCoverageReport :=
  let a := collectFreqs l i
  let b := collectFreqs r j
  let nn := freqSum a
  let hits := freqSemiCount a b
  let ndv := a.length
  let ov := keyOverlap a b
  { fkRows := l.length
    fkNonNullRows := nn
    fkNullRows := nullCount l i
    matchedRows := hits
    nonNullCoverage? := ratio? hits nn
    totalRowCoverage? := ratio? hits l.length
    nonNullCoverageBp := if nn = 0 then 10000 else (hits * 10000) / nn
    distinctKeyCoverageBp := if ndv = 0 then 10000 else (ov * 10000) / ndv
    isReferentiallyIntact := hits == nn }

theorem fkCoverageReport_matched_le_nonNull (l r : Table) (i j : Nat) :
    (fkCoverageReport l r i j).matchedRows ≤ (fkCoverageReport l r i j).fkNonNullRows :=
  freqSemiCount_le_freqSum (collectFreqs l i) (collectFreqs r j)

theorem fkCoverageReport_bounds_bp (l r : Table) (i j : Nat) :
    (fkCoverageReport l r i j).nonNullCoverageBp ≤ 10000 ∧
    (fkCoverageReport l r i j).distinctKeyCoverageBp ≤ 10000 := by
  dsimp only [fkCoverageReport]
  constructor
  · split
    · exact le_rfl
    · exact Nat.div_le_of_le_mul
        (Nat.mul_le_mul_right 10000 (freqSemiCount_le_freqSum (collectFreqs l i) (collectFreqs r j)))
  · split
    · exact le_rfl
    · exact Nat.div_le_of_le_mul
        (Nat.mul_le_mul_right 10000 (keyOverlap_le_left (collectFreqs l i) (collectFreqs r j)))

theorem fkCoverageReport_nonNullCoverage_unit {l r : Table} {i j : Nat} {q : ℚ}
    (hq : (fkCoverageReport l r i j).nonNullCoverage? = some q) :
    0 ≤ q ∧ q ≤ 1 :=
  ratio_bounds_of_le (fkCoverageReport_matched_le_nonNull l r i j) hq

theorem fkCoverageReport_totalCoverage_le_nonNull {l r : Table} {i j : Nat} {qt qn : ℚ}
    (hqt : (fkCoverageReport l r i j).totalRowCoverage? = some qt)
    (hqn : (fkCoverageReport l r i j).nonNullCoverage? = some qn) :
    qt ≤ qn := by
  dsimp only [fkCoverageReport, ratio?] at hqt hqn
  split at hqt
  · cases hqt
  · split at hqn
    · cases hqn
    · next hneL hneNN =>
      injection hqt with hqt'
      injection hqn with hqn'
      subst hqt' hqn'
      have hnn_le : freqSum (collectFreqs l i) ≤ l.length := by
        rw [collectFreqs_sum]; exact nonNullCount_le_length l i
      have hnn_pos : (0 : ℚ) < (freqSum (collectFreqs l i) : ℚ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero hneNN)
      have hnn_le_q : (freqSum (collectFreqs l i) : ℚ) ≤ (l.length : ℚ) :=
        Nat.cast_le.mpr hnn_le
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hnn_pos hnn_le_q

theorem fkCoverageReport_intact_iff_semijoin (l r : Table) (w i j : Nat)
    (hw : ∀ a ∈ l, a.length = w) (hi : i < w) :
    (fkCoverageReport l r i j).isReferentiallyIntact = true ↔
      (joinRows .semi (.eq (.col i) (.col (w + j))) l r).length = nonNullCount l i := by
  dsimp only [fkCoverageReport]
  rw [beq_iff_eq, collectFreqs_sum, semi_equijoin_length l r w i j hw hi]

theorem fkCoverageReport_matches_joinSummary (l r : Table) (i j : Nat) :
    (fkCoverageReport l r i j).nonNullCoverage? = (joinSummary l r i j).coverage := rfl

/-!
## #10 Unmatched Row Frequencies
-/

/-- Unmatched row decomposition and frequency summary for both sides of `l.i = r.j`. -/
structure UnmatchedRowReport where
  unmatchedLeftTotal : Nat
  unmatchedLeftNulls : Nat
  unmatchedLeftNonNulls : Nat
  unmatchedRightTotal : Nat
  unmatchedRightNulls : Nat
  unmatchedRightNonNulls : Nat
  leftUnmatchedRate? : Option ℚ
  rightUnmatchedRate? : Option ℚ
  leftUnmatchedRateBp : Nat
  rightUnmatchedRateBp : Nat
  unmatchedLeftKeyFreqs : List (Cell × Nat)
  deriving Repr, DecidableEq

/-- Compute unmatched row counts, rates, and unmatched non-NULL key frequencies. -/
def unmatchedRowReport (l r : Table) (i j : Nat) : UnmatchedRowReport :=
  let a := collectFreqs l i
  let b := collectFreqs r j
  let hitsL := freqSemiCount a b
  let hitsR := freqSemiCount b a
  let unL := l.length - hitsL
  let unR := r.length - hitsR
  { unmatchedLeftTotal := unL
    unmatchedLeftNulls := nullCount l i
    unmatchedLeftNonNulls := nonNullCount l i - hitsL
    unmatchedRightTotal := unR
    unmatchedRightNulls := nullCount r j
    unmatchedRightNonNulls := nonNullCount r j - hitsR
    leftUnmatchedRate? := ratio? unL l.length
    rightUnmatchedRate? := ratio? unR r.length
    leftUnmatchedRateBp := if l.length = 0 then 0 else (unL * 10000) / l.length
    rightUnmatchedRateBp := if r.length = 0 then 0 else (unR * 10000) / r.length
    unmatchedLeftKeyFreqs := a.filter fun e => freqLookup b e.1 == 0 }

theorem unmatchedRowReport_decomp (l r : Table) (i j : Nat) :
    let u := unmatchedRowReport l r i j
    u.unmatchedLeftNulls + u.unmatchedLeftNonNulls = u.unmatchedLeftTotal ∧
    u.unmatchedRightNulls + u.unmatchedRightNonNulls = u.unmatchedRightTotal := by
  dsimp only [unmatchedRowReport]
  have hL1 := nullCount_add_nonNullCount l i
  have hL2 : freqSemiCount (collectFreqs l i) (collectFreqs r j) ≤ nonNullCount l i := by
    rw [← collectFreqs_sum l i]; exact freqSemiCount_le_freqSum _ _
  have hR1 := nullCount_add_nonNullCount r j
  have hR2 : freqSemiCount (collectFreqs r j) (collectFreqs l i) ≤ nonNullCount r j := by
    rw [← collectFreqs_sum r j]; exact freqSemiCount_le_freqSum _ _
  omega

theorem unmatchedRowReport_left_eq_antijoin (l r : Table) (w i j : Nat)
    (hw : ∀ a ∈ l, a.length = w) (hi : i < w) :
    (unmatchedRowReport l r i j).unmatchedLeftTotal =
      (joinRows .anti (.eq (.col i) (.col (w + j))) l r).length := by
  dsimp only [unmatchedRowReport]
  exact (anti_equijoin_length l r w i j hw hi).symm

theorem unmatchedRowReport_left_add_semi (l r : Table) (i j : Nat) :
    (unmatchedRowReport l r i j).unmatchedLeftTotal +
      freqSemiCount (collectFreqs l i) (collectFreqs r j) = l.length := by
  dsimp only [unmatchedRowReport]
  have h1 : freqSemiCount (collectFreqs l i) (collectFreqs r j) ≤ nonNullCount l i := by
    rw [← collectFreqs_sum l i]; exact freqSemiCount_le_freqSum _ _
  have h2 : nonNullCount l i ≤ l.length := nonNullCount_le_length l i
  omega

theorem unmatchedRowReport_rates_le_10000 (l r : Table) (i j : Nat) :
    (unmatchedRowReport l r i j).leftUnmatchedRateBp ≤ 10000 ∧
    (unmatchedRowReport l r i j).rightUnmatchedRateBp ≤ 10000 := by
  dsimp only [unmatchedRowReport]
  exact ⟨div_mul_bp_le (Nat.sub_le _ _), div_mul_bp_le (Nat.sub_le _ _)⟩

theorem unmatchedLeftKeyFreqs_sum (l r : Table) (i j : Nat) :
    freqSum (unmatchedRowReport l r i j).unmatchedLeftKeyFreqs =
      (unmatchedRowReport l r i j).unmatchedLeftNonNulls := by
  dsimp only [unmatchedRowReport]
  rw [← collectFreqs_sum l i]
  set a := collectFreqs l i
  set b := collectFreqs r j
  have hpart :
      freqSum (a.filter fun e => freqLookup b e.1 == 0) + freqSemiCount a b = freqSum a := by
    unfold freqSum freqSemiCount
    induction a with
    | nil => simp
    | cons p rest ih =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      by_cases h0 : freqLookup b p.1 = 0
      · simp [h0]; omega
      · have hpos : 0 < freqLookup b p.1 := Nat.pos_of_ne_zero h0
        simp [h0, hpos]; omega
  omega

/-!
## #11 Conditional Join Selectivity After Filters
-/

/-- Conditional join selectivity report for `(l.filter pl) ⋈_{i=j} (r.filter pr)`. -/
structure ConditionalJoinSelectivity where
  filteredLeftRows : Nat
  filteredRightRows : Nat
  filteredPairs : Nat
  unfilteredPairs : Nat
  conditionalSelectivity? : Option ℚ
  overallSelectivity? : Option ℚ
  conditionalSelectivityBp : Nat
  pairRetentionBp : Nat
  joinInterval : CardInterval
  deriving Repr, DecidableEq

/-- Compute conditional join selectivity after applying filters `pl` (left) and `pr` (right),
reusing `ColumnDistribution.equiJoinInterval` for certified cardinality bounds. -/
def conditionalJoinSelectivity (l r : Table) (pl pr : Pred) (i j : Nat)
    (epoch : Nat := 0) : ConditionalJoinSelectivity :=
  let lf := l.filter (test pl)
  let rf := r.filter (test pr)
  let dl := collectColumnDistribution lf i (epoch := epoch)
  let dr := collectColumnDistribution rf j (epoch := epoch)
  let fPairs := freqInnerProduct dl.frequencies dr.frequencies
  let uPairs := freqInnerProduct (collectFreqs l i) (collectFreqs r j)
  let fCart := lf.length * rf.length
  { filteredLeftRows := lf.length
    filteredRightRows := rf.length
    filteredPairs := fPairs
    unfilteredPairs := uPairs
    conditionalSelectivity? := ratio? fPairs fCart
    overallSelectivity? := ratio? fPairs (l.length * r.length)
    conditionalSelectivityBp := if fCart = 0 then 0 else (fPairs * 10000) / fCart
    pairRetentionBp := if uPairs = 0 then 0 else (fPairs * 10000) / uPairs
    joinInterval := dl.equiJoinInterval dr }

theorem conditionalJoinSelectivity_pairs_exact (l r : Table) (pl pr : Pred) (w i j epoch : Nat)
    (hw : ∀ a ∈ l, a.length = w) (hi : i < w) :
    (conditionalJoinSelectivity l r pl pr i j epoch).filteredPairs =
      (joinRows .inner (.eq (.col i) (.col (w + j)))
        (l.filter (test pl)) (r.filter (test pr))).length := by
  dsimp only [conditionalJoinSelectivity, collectColumnDistribution]
  have hwf : ∀ a ∈ l.filter (test pl), a.length = w :=
    fun a ha => hw a (List.mem_filter.mp ha).1
  exact (inner_equijoin_length (l.filter (test pl)) (r.filter (test pr)) w i j hwf hi).symm

theorem conditionalJoinSelectivity_interval_sound (l r : Table) (pl pr : Pred) (w i j epoch : Nat)
    (hw : ∀ a ∈ l, a.length = w) (hi : i < w) :
    let s := conditionalJoinSelectivity l r pl pr i j epoch
    s.joinInterval.WF ∧
    s.joinInterval.Contains
      (joinRows .inner (.eq (.col i) (.col (w + j)))
        (l.filter (test pl)) (r.filter (test pr))).length := by
  dsimp only [conditionalJoinSelectivity]
  have hwf : ∀ a ∈ l.filter (test pl), a.length = w :=
    fun a ha => hw a (List.mem_filter.mp ha).1
  exact collectColumnDistribution_equiJoin_sound
    (l.filter (test pl)) (r.filter (test pr)) w i j 8 10 epoch hwf hi

theorem conditionalJoinSelectivity_pairs_le_unfiltered (l r : Table) (pl pr : Pred)
    (i j epoch : Nat) :
    (conditionalJoinSelectivity l r pl pr i j epoch).filteredPairs ≤
      (conditionalJoinSelectivity l r pl pr i j epoch).unfilteredPairs := by
  dsimp only [conditionalJoinSelectivity, collectColumnDistribution]
  exact freqInnerProduct_filter_tables_le l r pl pr i j

theorem conditionalJoinSelectivity_pairs_le_cartesian (l r : Table) (pl pr : Pred)
    (i j epoch : Nat) :
    (conditionalJoinSelectivity l r pl pr i j epoch).filteredPairs ≤
      (conditionalJoinSelectivity l r pl pr i j epoch).filteredLeftRows *
        (conditionalJoinSelectivity l r pl pr i j epoch).filteredRightRows := by
  dsimp only [conditionalJoinSelectivity, collectColumnDistribution]
  calc
    freqInnerProduct (collectFreqs (l.filter (test pl)) i) (collectFreqs (r.filter (test pr)) j)
      ≤ freqSum (collectFreqs (l.filter (test pl)) i) *
          freqSum (collectFreqs (r.filter (test pr)) j) :=
        freqInnerProduct_le_prod _ _
    _ = nonNullCount (l.filter (test pl)) i * nonNullCount (r.filter (test pr)) j := by
        rw [collectFreqs_sum, collectFreqs_sum]
    _ ≤ (l.filter (test pl)).length * (r.filter (test pr)).length :=
        Nat.mul_le_mul (nonNullCount_le_length _ _) (nonNullCount_le_length _ _)

theorem conditionalJoinSelectivity_bounds_bp (l r : Table) (pl pr : Pred) (i j epoch : Nat) :
    (conditionalJoinSelectivity l r pl pr i j epoch).conditionalSelectivityBp ≤ 10000 ∧
    (conditionalJoinSelectivity l r pl pr i j epoch).pairRetentionBp ≤ 10000 := by
  have hcart := conditionalJoinSelectivity_pairs_le_cartesian l r pl pr i j epoch
  have hunf := conditionalJoinSelectivity_pairs_le_unfiltered l r pl pr i j epoch
  dsimp only [conditionalJoinSelectivity] at hcart hunf ⊢
  exact ⟨div_mul_bp_le hcart, div_mul_bp_le hunf⟩

/-!
## #12 Cross-Relation Heavy-Hitter Alignment
-/

/-- Cross-relation heavy-hitter alignment and skew-amplification risk summary. -/
structure HeavyHitterAlignment where
  leftHeavyCount : Nat
  rightHeavyCount : Nat
  alignedHeavyKeys : Nat
  heavyPairs : Nat
  totalPairs : Nat
  heavyPairShareBp : Nat
  alignmentScoreBp : Nat
  isSkewRisk : Bool
  deriving Repr, DecidableEq

/-- Measure heavy-hitter overlap and join-pair share between `l.i` and `r.j`. -/
def heavyHitterAlignment (l r : Table) (i j : Nat)
    (heavyBp : Nat := 1000) (riskBp : Nat := 5000) : HeavyHitterAlignment :=
  let a := collectFreqs l i
  let b := collectFreqs r j
  let ha := heavyHitters a heavyBp
  let hb := heavyHitters b heavyBp
  let aligned := keyOverlap ha hb
  let hPairs := freqInnerProduct ha hb
  let tPairs := freqInnerProduct a b
  let shareBp := if tPairs = 0 then 0 else (hPairs * 10000) / tPairs
  let denom := min ha.length hb.length
  { leftHeavyCount := ha.length
    rightHeavyCount := hb.length
    alignedHeavyKeys := aligned
    heavyPairs := hPairs
    totalPairs := tPairs
    heavyPairShareBp := shareBp
    alignmentScoreBp := if denom = 0 then 0 else (aligned * 10000) / denom
    isSkewRisk := decide (0 < aligned ∧ riskBp ≤ shareBp) }

theorem heavyHitterAlignment_heavyPairs_le_total (l r : Table) (i j heavyBp riskBp : Nat) :
    (heavyHitterAlignment l r i j heavyBp riskBp).heavyPairs ≤
      (heavyHitterAlignment l r i j heavyBp riskBp).totalPairs := by
  dsimp only [heavyHitterAlignment, heavyHitters]
  exact freqInnerProduct_filter_le (collectFreqs_nodup r j) _ _

theorem heavyHitterAlignment_aligned_le_min (l r : Table) (i j heavyBp riskBp : Nat) :
    let h := heavyHitterAlignment l r i j heavyBp riskBp
    h.alignedHeavyKeys ≤ min h.leftHeavyCount h.rightHeavyCount := by
  dsimp only [heavyHitterAlignment]
  set ha := heavyHitters (collectFreqs l i) heavyBp
  set hb := heavyHitters (collectFreqs r j) heavyBp
  have hnda : (ha.map Prod.fst).Nodup :=
    (collectFreqs_nodup l i).sublist ((List.filter_sublist).map Prod.fst)
  have hndb : (hb.map Prod.fst).Nodup :=
    (collectFreqs_nodup r j).sublist ((List.filter_sublist).map Prod.fst)
  have hposa : ∀ p ∈ ha, 0 < p.2 := fun p hp =>
    collectFreqs_pos l i p (List.mem_filter.mp hp).1
  have hposb : ∀ p ∈ hb, 0 < p.2 := fun p hp =>
    collectFreqs_pos r j p (List.mem_filter.mp hp).1
  apply Nat.le_min.mpr
  constructor
  · exact keyOverlap_le_left ha hb
  · rw [keyOverlap_comm hnda hndb hposa hposb]
    exact keyOverlap_le_left hb ha

theorem heavyHitterAlignment_bounds_bp (l r : Table) (i j heavyBp riskBp : Nat) :
    (heavyHitterAlignment l r i j heavyBp riskBp).heavyPairShareBp ≤ 10000 ∧
    (heavyHitterAlignment l r i j heavyBp riskBp).alignmentScoreBp ≤ 10000 := by
  have hp := heavyHitterAlignment_heavyPairs_le_total l r i j heavyBp riskBp
  have ha := heavyHitterAlignment_aligned_le_min l r i j heavyBp riskBp
  dsimp only [heavyHitterAlignment] at hp ha ⊢
  exact ⟨div_mul_bp_le hp, div_mul_bp_le ha⟩

theorem heavyHitterAlignment_disjoint_zero {l r : Table} {i j heavyBp riskBp : Nat}
    (h : (heavyHitterAlignment l r i j heavyBp riskBp).alignedHeavyKeys = 0) :
    (heavyHitterAlignment l r i j heavyBp riskBp).heavyPairs = 0 := by
  dsimp only [heavyHitterAlignment] at h ⊢
  exact keyOverlap_zero_implies_innerProduct_zero h

theorem heavyHitterAlignment_matches_joinSummary (l r : Table) (i j heavyBp riskBp : Nat) :
    (heavyHitterAlignment l r i j heavyBp riskBp).heavyPairs =
      (joinSummary l r i j heavyBp).heavyPairs := rfl

/-!
## #13 Multi-Hop Relationship Cardinality Propagation
-/

/-- Per-hop fanout specification for multi-hop join cardinality propagation. -/
structure HopSpec where
  minFanout : Nat
  avgFanoutNum : Nat
  avgFanoutDen : Nat
  maxFanout : Nat
  deriving Repr, DecidableEq

/-- Extract a sound `HopSpec` for equijoin hop `l.i = r.j`. -/
def hopSpecFromTables (l r : Table) (i j : Nat) : HopSpec :=
  let a := collectFreqs l i
  let b := collectFreqs r j
  let unmatched := l.length - freqSemiCount a b
  { minFanout := if unmatched = 0 then 1 else 0
    avgFanoutNum := freqInnerProduct a b
    avgFanoutDen := l.length
    maxFanout := maxFreq b }

/-- Propagate a certified `CardInterval` across one join hop. -/
def propagateHop (iv : CardInterval) (hop : HopSpec) : CardInterval :=
  let lo := iv.lower * hop.minFanout
  let hi := iv.upper * hop.maxFanout
  let est := if hop.avgFanoutDen = 0 then 0 else (iv.estimate * hop.avgFanoutNum) / hop.avgFanoutDen
  CardInterval.ofBounds lo est hi

/-- Propagate a certified `CardInterval` along a multi-hop join chain. -/
def propagateMultiHop (base : CardInterval) (hops : List HopSpec) : CardInterval :=
  hops.foldl propagateHop base

/-- Point-estimate multi-hop propagation delegating each hop to `SummonDB.DAG.joinEstimate`. -/
def multiHopDAGEstimate (s : Stats) (baseRows : Nat)
    (hops : List (Pred × Nat × JoinKind)) : Nat :=
  hops.foldl (fun acc hop => DAG.joinEstimate s hop.1 acc hop.2.1 hop.2.2 none) baseRows

theorem propagateHop_wf (iv : CardInterval) (hop : HopSpec) :
    (propagateHop iv hop).WF :=
  CardInterval.ofBounds_wf _ _ _

theorem propagateMultiHop_wf {base : CardInterval} (hbase : base.WF) (hops : List HopSpec) :
    (propagateMultiHop base hops).WF := by
  induction hops generalizing base with
  | nil => exact hbase
  | cons h rest ih =>
    exact ih (propagateHop_wf base h)

theorem propagateHop_sound {iv : CardInterval} {hop : HopSpec} {n actual : Nat}
    (hiv : iv.Contains n)
    (hlo : n * hop.minFanout ≤ actual)
    (hhi : actual ≤ n * hop.maxFanout) :
    (propagateHop iv hop).Contains actual := by
  unfold propagateHop
  apply CardInterval.ofBounds_contains
  · exact le_trans (Nat.mul_le_mul_right hop.minFanout hiv.1) hlo
  · exact le_trans hhi (Nat.mul_le_mul_right hop.maxFanout hiv.2)

/-- Inductive soundness of multi-hop cardinality interval propagation along an execution trace. -/
theorem propagateMultiHop_sound (base : CardInterval) (hops : List HopSpec)
    (cards : List Nat)
    (hhead : cards.head? = some c0)
    (hlen : cards.length = hops.length + 1)
    (hbase : base.Contains c0)
    (hstep : ∀ (k : Nat) (hk : k < hops.length),
      cards[k]'(by omega) * (hops[k]'hk).minFanout ≤ cards[k + 1]'(by omega) ∧
      cards[k + 1]'(by omega) ≤ cards[k]'(by omega) * (hops[k]'hk).maxFanout) :
    (propagateMultiHop base hops).Contains (cards[hops.length]'(by omega)) := by
  induction hops generalizing base cards c0 with
  | nil =>
    cases cards with
    | nil => simp at hhead
    | cons x xs =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      simpa [propagateMultiHop] using hbase
  | cons h rest ih =>
    cases cards with
    | nil => simp at hhead
    | cons x xs =>
      cases xs with
      | nil => simp at hlen
      | cons y ys =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst hhead
        have h0 := hstep 0 (Nat.zero_lt_succ rest.length)
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h0
        have hnext : (propagateHop base h).Contains y :=
          propagateHop_sound hbase h0.1 h0.2
        have hlen' : (y :: ys).length = rest.length + 1 := by
          simp only [List.length_cons] at hlen ⊢
          omega
        have hrest_step : ∀ (k : Nat) (hk : k < rest.length),
            (y :: ys)[k]'(by omega) * (rest[k]'hk).minFanout ≤
              (y :: ys)[k + 1]'(by omega) ∧
            (y :: ys)[k + 1]'(by omega) ≤
              (y :: ys)[k]'(by omega) * (rest[k]'hk).maxFanout := by
          intro k hk
          have hk' : k + 1 < (h :: rest).length := by simp; omega
          simpa using hstep (k + 1) hk'
        simpa [propagateMultiHop] using
          ih (propagateHop base h) (y :: ys) rfl hlen' hnext hrest_step

theorem hopSpecFromTables_sound (l r : Table) (w i j : Nat)
    (hw : ∀ a ∈ l, a.length = w) (hi : i < w) :
    let hop := hopSpecFromTables l r i j
    let joined := (joinRows .inner (.eq (.col i) (.col (w + j))) l r).length
    l.length * hop.minFanout ≤ joined ∧ joined ≤ l.length * hop.maxFanout := by
  dsimp only [hopSpecFromTables]
  rw [inner_equijoin_length l r w i j hw hi]
  constructor
  · split
    · next hzero =>
      have hsemi_le : freqSemiCount (collectFreqs l i) (collectFreqs r j) ≤ l.length :=
        le_trans (freqSemiCount_le_freqSum _ _) (by rw [collectFreqs_sum]; exact nonNullCount_le_length l i)
      have hsemi_eq : freqSemiCount (collectFreqs l i) (collectFreqs r j) = l.length := by omega
      rw [Nat.mul_one, ← hsemi_eq]
      exact freqSemiCount_le_innerProduct _ _
    · simp
  · calc
      freqInnerProduct (collectFreqs l i) (collectFreqs r j)
        ≤ freqSum (collectFreqs l i) * maxFreq (collectFreqs r j) :=
          freqInnerProduct_le_mul_maxFreq _ _
      _ = nonNullCount l i * maxFreq (collectFreqs r j) := by rw [collectFreqs_sum]
      _ ≤ l.length * maxFreq (collectFreqs r j) :=
          Nat.mul_le_mul_right _ (nonNullCount_le_length l i)

theorem propagateMultiHop_nil (base : CardInterval) :
    propagateMultiHop base [] = base := rfl

theorem propagateMultiHop_append (base : CardInterval) (h1 h2 : List HopSpec) :
    propagateMultiHop base (h1 ++ h2) = propagateMultiHop (propagateMultiHop base h1) h2 :=
  List.foldl_append

/-!
## #14 Many-to-Many Expansion Factors
-/

/-- Many-to-many join expansion factor and multiplicity summary for `l.i = r.j`. -/
structure ManyToManyExpansion where
  leftRows : Nat
  rightRows : Nat
  pairs : Nat
  leftMaxMult : Nat
  rightMaxMult : Nat
  expansionRatio? : Option ℚ
  leftExpansion? : Option ℚ
  rightExpansion? : Option ℚ
  expansionFactorBp : Nat
  worstCaseExpansionBound : Nat
  isManyToMany : Bool
  isExpanding : Bool
  deriving Repr, DecidableEq

/-- Compute many-to-many expansion factors and worst-case multiplicity bounds for `l.i = r.j`. -/
def manyToManyExpansion (l r : Table) (i j : Nat) : ManyToManyExpansion :=
  let a := collectFreqs l i
  let b := collectFreqs r j
  let pairs := freqInnerProduct a b
  let lMax := maxFreq a
  let rMax := maxFreq b
  let denom := max l.length r.length
  { leftRows := l.length
    rightRows := r.length
    pairs := pairs
    leftMaxMult := lMax
    rightMaxMult := rMax
    expansionRatio? := ratio? pairs denom
    leftExpansion? := ratio? pairs l.length
    rightExpansion? := ratio? pairs r.length
    expansionFactorBp := if denom = 0 then 0 else (pairs * 10000) / denom
    worstCaseExpansionBound := min (nonNullCount l i * rMax) (nonNullCount r j * lMax)
    isManyToMany := decide (1 < lMax ∧ 1 < rMax)
    isExpanding := decide (denom < pairs) }

theorem manyToManyExpansion_pairs_le_worstCase (l r : Table) (i j : Nat) :
    (manyToManyExpansion l r i j).pairs ≤ (manyToManyExpansion l r i j).worstCaseExpansionBound := by
  dsimp only [manyToManyExpansion]
  apply Nat.le_min.mpr
  constructor
  · rw [← collectFreqs_sum l i]
    exact freqInnerProduct_le_mul_maxFreq (collectFreqs l i) (collectFreqs r j)
  · rw [freqInnerProduct_collectFreqs_comm l r i j, ← collectFreqs_sum r j]
    exact freqInnerProduct_le_mul_maxFreq (collectFreqs r j) (collectFreqs l i)

theorem manyToManyExpansion_pairs_le_cartesian (l r : Table) (i j : Nat) :
    (manyToManyExpansion l r i j).pairs ≤
      (manyToManyExpansion l r i j).leftRows * (manyToManyExpansion l r i j).rightRows := by
  dsimp only [manyToManyExpansion]
  calc
    freqInnerProduct (collectFreqs l i) (collectFreqs r j)
      ≤ freqSum (collectFreqs l i) * freqSum (collectFreqs r j) :=
        freqInnerProduct_le_prod _ _
    _ = nonNullCount l i * nonNullCount r j := by rw [collectFreqs_sum, collectFreqs_sum]
    _ ≤ l.length * r.length :=
        Nat.mul_le_mul (nonNullCount_le_length l i) (nonNullCount_le_length r j)

/-- If either join key is unique (`maxMult ≤ 1`), the join cannot expand beyond `max(|l|, |r|)`. -/
theorem manyToManyExpansion_unique_nonExpanding {l r : Table} {i j : Nat}
    (huniq : (manyToManyExpansion l r i j).leftMaxMult ≤ 1 ∨
             (manyToManyExpansion l r i j).rightMaxMult ≤ 1) :
    (manyToManyExpansion l r i j).pairs ≤ max l.length r.length ∧
    (manyToManyExpansion l r i j).isExpanding = false := by
  have hwc := manyToManyExpansion_pairs_le_worstCase l r i j
  dsimp only [manyToManyExpansion] at huniq hwc ⊢
  have hle : freqInnerProduct (collectFreqs l i) (collectFreqs r j) ≤ max l.length r.length := by
    rcases huniq with hl | hr
    · have h1 : freqInnerProduct (collectFreqs l i) (collectFreqs r j) ≤
          nonNullCount r j * maxFreq (collectFreqs l i) :=
        le_trans hwc (Nat.min_le_right _ _)
      have h2 : nonNullCount r j * maxFreq (collectFreqs l i) ≤ nonNullCount r j * 1 :=
        Nat.mul_le_mul_left _ hl
      have h3 : nonNullCount r j ≤ r.length := nonNullCount_le_length r j
      omega
    · have h1 : freqInnerProduct (collectFreqs l i) (collectFreqs r j) ≤
          nonNullCount l i * maxFreq (collectFreqs r j) :=
        le_trans hwc (Nat.min_le_left _ _)
      have h2 : nonNullCount l i * maxFreq (collectFreqs r j) ≤ nonNullCount l i * 1 :=
        Nat.mul_le_mul_left _ hr
      have h3 : nonNullCount l i ≤ l.length := nonNullCount_le_length l i
      omega
  refine ⟨hle, ?_⟩
  simp [Nat.not_lt.mpr hle]

theorem manyToManyExpansion_unique_ratio_le_one {l r : Table} {i j : Nat} {q : ℚ}
    (huniq : (manyToManyExpansion l r i j).leftMaxMult ≤ 1 ∨
             (manyToManyExpansion l r i j).rightMaxMult ≤ 1)
    (hq : (manyToManyExpansion l r i j).expansionRatio? = some q) :
    0 ≤ q ∧ q ≤ 1 :=
  ratio_bounds_of_le (manyToManyExpansion_unique_nonExpanding huniq).1 hq

theorem manyToManyExpansion_matches_joinSummary (l r : Table) (i j : Nat) :
    (manyToManyExpansion l r i j).expansionRatio? = (joinSummary l r i j).expansion := rfl

end SummonDB.Statistics
