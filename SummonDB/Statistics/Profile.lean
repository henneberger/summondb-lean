import SummonDB.Metadata.Cardinality
import SummonDB.Statistics.Histogram

namespace SummonDB.Statistics

/-!
## Provenance and Certified Cardinality Intervals
-/

inductive CollectionMethod where
  | exact
  | sampled (sampleRows : Nat) (populationRows : Nat)
  | indexDive
  | feedback (observedRows : Nat)
  | synthetic
  deriving Repr, DecidableEq

structure StatProvenance where
  method : CollectionMethod := .exact
  epoch : Nat := 0
  stale : Bool := false
  deriving Repr, DecidableEq

def StatProvenance.isExactFresh (p : StatProvenance) : Bool :=
  p.method == .exact && !p.stale

def StatProvenance.isSampled (p : StatProvenance) : Bool :=
  match p.method with
  | .sampled _ _ => true
  | _ => false

theorem StatProvenance.sampled_not_exactFresh (s n epoch : Nat) (st : Bool) :
    (StatProvenance.mk (.sampled s n) epoch st).isExactFresh = false := rfl

theorem StatProvenance.stale_not_exactFresh (m : CollectionMethod) (epoch : Nat) :
    (StatProvenance.mk m epoch true).isExactFresh = false := by
  simp [StatProvenance.isExactFresh]

theorem StatProvenance.feedback_not_exactFresh (obs epoch : Nat) (st : Bool) :
    (StatProvenance.mk (.feedback obs) epoch st).isExactFresh = false := rfl

theorem StatProvenance.synthetic_not_exactFresh (epoch : Nat) (st : Bool) :
    (StatProvenance.mk .synthetic epoch st).isExactFresh = false := rfl

structure CardInterval where
  lower : Nat
  estimate : Nat
  upper : Nat
  deriving Repr, DecidableEq

def CardInterval.WF (iv : CardInterval) : Prop :=
  iv.lower ≤ iv.estimate ∧ iv.estimate ≤ iv.upper

def CardInterval.Contains (iv : CardInterval) (actual : Nat) : Prop :=
  iv.lower ≤ actual ∧ actual ≤ iv.upper

def CardInterval.exact (n : Nat) : CardInterval :=
  ⟨n, n, n⟩

def CardInterval.ofBounds (lo est hi : Nat) : CardInterval :=
  let hi' := max lo hi
  ⟨lo, min hi' (max lo est), hi'⟩

def CardInterval.intersect (a b : CardInterval) (est : Nat) : CardInterval :=
  let lo := max a.lower b.lower
  let hi := min a.upper b.upper
  if lo ≤ hi then ⟨lo, min hi (max lo est), hi⟩
  else CardInterval.ofBounds (min a.lower b.lower) est (max a.upper b.upper)

def CardInterval.add (a b : CardInterval) : CardInterval :=
  ⟨a.lower + b.lower, a.estimate + b.estimate, a.upper + b.upper⟩

def CardInterval.mul (a b : CardInterval) : CardInterval :=
  ⟨a.lower * b.lower, a.estimate * b.estimate, a.upper * b.upper⟩

theorem CardInterval.exact_wf (n : Nat) : (CardInterval.exact n).WF :=
  ⟨le_rfl, le_rfl⟩

theorem CardInterval.exact_contains (n : Nat) : (CardInterval.exact n).Contains n :=
  ⟨le_rfl, le_rfl⟩

theorem CardInterval.ofBounds_wf (lo est hi : Nat) : (CardInterval.ofBounds lo est hi).WF := by
  unfold CardInterval.ofBounds CardInterval.WF
  dsimp only
  omega

theorem CardInterval.ofBounds_contains {lo est hi actual : Nat}
    (hlo : lo ≤ actual) (hhi : actual ≤ hi) :
    (CardInterval.ofBounds lo est hi).Contains actual := by
  unfold CardInterval.ofBounds CardInterval.Contains
  dsimp only
  omega

theorem CardInterval.intersect_wf (a b : CardInterval) (est : Nat) :
    (CardInterval.intersect a b est).WF := by
  unfold CardInterval.intersect
  dsimp only
  split
  · simp only [CardInterval.WF]; omega
  · exact CardInterval.ofBounds_wf _ _ _

theorem CardInterval.intersect_contains {a b : CardInterval} {actual : Nat}
    (ha : a.Contains actual) (hb : b.Contains actual) (est : Nat) :
    (CardInterval.intersect a b est).Contains actual := by
  unfold CardInterval.intersect CardInterval.Contains at *
  have hle : max a.lower b.lower ≤ min a.upper b.upper := by omega
  simp only [hle, ↓reduceIte]
  omega

theorem CardInterval.add_contains {a b : CardInterval} {x y : Nat}
    (ha : a.Contains x) (hb : b.Contains y) :
    (CardInterval.add a b).Contains (x + y) := by
  exact ⟨Nat.add_le_add ha.1 hb.1, Nat.add_le_add ha.2 hb.2⟩

theorem CardInterval.mul_contains {a b : CardInterval} {x y : Nat}
    (ha : a.Contains x) (hb : b.Contains y) :
    (CardInterval.mul a b).Contains (x * y) := by
  unfold CardInterval.mul CardInterval.Contains at *
  exact ⟨Nat.mul_le_mul ha.1 hb.1, Nat.mul_le_mul ha.2 hb.2⟩

/-!
## Exact Column Distribution Profile and Consistency Validation
-/

structure ColumnDistribution where
  rowCount : Nat
  nullCount : Nat
  nonNullCount : Nat
  ndv : Nat
  lowerNum : Option ℚ
  upperNum : Option ℚ
  frequencies : List (Cell × Nat)
  mcvs : List (Cell × Nat)
  maxFreq : Nat
  sumSqFreq : Nat
  skewFactorBp : Nat
  topKeyShareBp : Nat
  equiWidth : Histogram
  equiDepth : Histogram
  provenance : StatProvenance := {}
  deriving Repr, DecidableEq

def collectColumnDistribution (t : Table) (col : Nat)
    (numBuckets : Nat := 8) (mcvLimit : Nat := 10)
    (epoch : Nat := 0) : ColumnDistribution :=
  let freqs := collectFreqs t col
  let nums := numericValues t col
  { rowCount := t.length
    nullCount := nullCount t col
    nonNullCount := nonNullCount t col
    ndv := nonNullNDV t col
    lowerNum := lowerNum? t col
    upperNum := upperNum? t col
    frequencies := freqs
    mcvs := mcvList freqs mcvLimit
    maxFreq := maxFreq freqs
    sumSqFreq := sumSqFreq freqs
    skewFactorBp := skewFactorBp freqs
    topKeyShareBp := topKeyShareBp freqs
    equiWidth := buildEquiWidth nums numBuckets
    equiDepth := buildEquiDepth nums numBuckets
    provenance := { method := .exact, epoch := epoch, stale := false } }

/-- Project a rich `ColumnDistribution` to the `ColumnStats` API. -/
def ColumnDistribution.toColumnStats (d : ColumnDistribution) : ColumnStats :=
  { distinct := some d.ndv, lower := d.lowerNum, upper := d.upperNum }

/-- Sanity validator catching inconsistent NDV, invalid extrema, skewed invariant violations,
or stale statistics before downstream consumers trust the distribution. -/
def ColumnDistribution.consistent (d : ColumnDistribution) : Bool :=
  !d.provenance.stale &&
  (d.nullCount + d.nonNullCount == d.rowCount) &&
  decide (d.ndv ≤ d.nonNullCount) &&
  ((d.nonNullCount == 0) == (d.ndv == 0)) &&
  decide (d.maxFreq ≤ d.nonNullCount) &&
  decide (d.nonNullCount ≤ d.ndv * d.maxFreq) &&
  decide (d.nonNullCount * d.nonNullCount ≤ d.ndv * d.sumSqFreq) &&
  (d.lowerNum.all fun lo => d.upperNum.all fun hi => decide (lo ≤ hi))

theorem collectColumnDistribution_consistent (t : Table) (col numBuckets mcvLimit epoch : Nat) :
    (collectColumnDistribution t col numBuckets mcvLimit epoch).consistent = true := by
  unfold collectColumnDistribution ColumnDistribution.consistent
  dsimp only
  have h1 : nullCount t col + nonNullCount t col = t.length := nullCount_add_nonNullCount t col
  have h2 : nonNullNDV t col ≤ nonNullCount t col := nonNullNDV_le_nonNullCount t col
  have h3 : (nonNullCount t col == 0) = (nonNullNDV t col == 0) := by
    by_cases h0 : nonNullCount t col = 0
    · have hndv : nonNullNDV t col = 0 := (nonNullNDV_eq_zero_iff t col).mpr h0
      simp [h0, hndv]
    · have hndv : nonNullNDV t col ≠ 0 := fun h => h0 ((nonNullNDV_eq_zero_iff t col).mp h)
      simp [h0, hndv]
  have h4 : maxFreq (collectFreqs t col) ≤ nonNullCount t col := by
    rw [← collectFreqs_sum t col]
    exact maxFreq_le_freqSum (collectFreqs t col)
  have h5 : nonNullCount t col ≤ nonNullNDV t col * maxFreq (collectFreqs t col) := by
    rw [← collectFreqs_sum t col]
    exact freqSum_le_length_mul_maxFreq (collectFreqs t col)
  have h6 : nonNullCount t col * nonNullCount t col ≤
      nonNullNDV t col * sumSqFreq (collectFreqs t col) := by
    rw [← collectFreqs_sum t col]
    exact sq_freqSum_le_length_mul_sumSqFreq (collectFreqs t col)
  have h7 : ((lowerNum? t col).all fun lo => (upperNum? t col).all fun hi => decide (lo ≤ hi)) = true := by
    cases hlo : lowerNum? t col with
    | none => simp
    | some lo =>
      cases hhi : upperNum? t col with
      | none => simp
      | some hi =>
        simp [lowerNum_le_upperNum hlo hhi]
  simp [h1, h2, h3, h4, h5, h6, h7]

theorem ColumnDistribution.consistent_not_stale {d : ColumnDistribution}
    (hc : d.consistent = true) : d.provenance.stale = false := by
  unfold ColumnDistribution.consistent at hc
  cases h : d.provenance.stale
  · rfl
  · simp [h] at hc

/-- Build a sampled `ColumnDistribution` from a sample `sample` of a population of size
`populationRows`. Explicitly tagged with `CollectionMethod.sampled`, so downstream consumers
distinguish sampled estimates from certified exact bounds. -/
def collectSampledColumnDistribution (sample : Table) (populationRows col : Nat)
    (numBuckets : Nat := 8) (mcvLimit : Nat := 10)
    (epoch : Nat := 0) : ColumnDistribution :=
  let freqs := collectFreqs sample col
  let nums := numericValues sample col
  let scale (n : Nat) : Nat :=
    if sample.length = 0 then 0 else min populationRows ((n * populationRows) / sample.length)
  let sNull := scale (nullCount sample col)
  let sNonNull := populationRows - sNull
  let sNdv := if sNonNull = 0 then 0 else min sNonNull (max 1 (nonNullNDV sample col))
  { rowCount := populationRows
    nullCount := sNull
    nonNullCount := sNonNull
    ndv := sNdv
    lowerNum := lowerNum? sample col
    upperNum := upperNum? sample col
    frequencies := freqs
    mcvs := mcvList freqs mcvLimit
    maxFreq := scale (maxFreq freqs)
    sumSqFreq := sumSqFreq freqs
    skewFactorBp := skewFactorBp freqs
    topKeyShareBp := topKeyShareBp freqs
    equiWidth := buildEquiWidth nums numBuckets
    equiDepth := buildEquiDepth nums numBuckets
    provenance := { method := .sampled sample.length populationRows, epoch := epoch, stale := false } }

theorem collectSampledColumnDistribution_not_exactFresh
    (sample : Table) (populationRows col numBuckets mcvLimit epoch : Nat) :
    (collectSampledColumnDistribution sample populationRows col numBuckets mcvLimit epoch).provenance.isExactFresh = false :=
  rfl

/-!
## Certified Filter & Join Cardinality Intervals from `ColumnDistribution`
-/

def ColumnDistribution.filterIsNullInterval (d : ColumnDistribution) : CardInterval :=
  if d.provenance.isExactFresh then CardInterval.exact d.nullCount
  else CardInterval.ofBounds 0 d.nullCount d.rowCount

private def intersectHistInterval (w d : Histogram)
    (lower est upper : Histogram → Nat) : CardInterval :=
  let ivW := CardInterval.ofBounds (lower w) (est w) (upper w)
  let ivD := CardInterval.ofBounds (lower d) (est d) (upper d)
  CardInterval.intersect ivW ivD (est d)

def ColumnDistribution.filterEqInterval (d : ColumnDistribution) (v : Cell) : CardInterval :=
  if v = .null then CardInterval.exact 0
  else if d.provenance.isExactFresh then
    CardInterval.exact (freqLookup d.frequencies v)
  else
    let uniform := if d.ndv = 0 then 0 else d.nonNullCount / d.ndv
    match v.number? with
    | some q =>
      CardInterval.ofBounds 0 (min d.nonNullCount (d.equiDepth.estimateEq q)) d.rowCount
    | none => CardInterval.ofBounds 0 uniform d.nonNullCount

def ColumnDistribution.filterGtInterval (d : ColumnDistribution) (c : ℚ) : CardInterval :=
  if d.provenance.isExactFresh then
    intersectHistInterval d.equiWidth d.equiDepth
      (·.rangeGtLower c) (·.estimateGt c) (·.rangeGtUpper c)
  else
    CardInterval.ofBounds 0 (min d.rowCount (d.equiDepth.estimateGt c)) d.rowCount

def ColumnDistribution.filterLtInterval (d : ColumnDistribution) (c : ℚ) : CardInterval :=
  if d.provenance.isExactFresh then
    intersectHistInterval d.equiWidth d.equiDepth
      (·.rangeLtLower c) (·.estimateLt c) (·.rangeLtUpper c)
  else
    CardInterval.ofBounds 0 (min d.rowCount (d.equiDepth.estimateLt c)) d.rowCount

theorem ColumnDistribution.filterGtInterval_unverified_wide {d : ColumnDistribution}
    (h : d.provenance.isExactFresh = false) (c : ℚ) :
    (d.filterGtInterval c).lower = 0 ∧ (d.filterGtInterval c).upper = d.rowCount := by
  simp [ColumnDistribution.filterGtInterval, h, CardInterval.ofBounds]

theorem ColumnDistribution.filterLtInterval_unverified_wide {d : ColumnDistribution}
    (h : d.provenance.isExactFresh = false) (c : ℚ) :
    (d.filterLtInterval c).lower = 0 ∧ (d.filterLtInterval c).upper = d.rowCount := by
  simp [ColumnDistribution.filterLtInterval, h, CardInterval.ofBounds]

/-- Certified interval for inner equi-join `l.c1 = r.c2`.
Exact when both distributions are exact and fresh; otherwise falls back to containment-uniform
estimate `(l.nonNull * r.nonNull) / max(l.ndv, r.ndv)` bounded by `l.nonNull * r.nonNull`. -/
def ColumnDistribution.equiJoinInterval (l r : ColumnDistribution) : CardInterval :=
  if l.provenance.isExactFresh && r.provenance.isExactFresh then
    CardInterval.exact (freqInnerProduct l.frequencies r.frequencies)
  else
    let denom := max l.ndv r.ndv
    let est := if denom = 0 then 0 else (l.nonNullCount * r.nonNullCount) / denom
    CardInterval.ofBounds 0 est (l.nonNullCount * r.nonNullCount)

theorem collectColumnDistribution_filterIsNull_sound
    (t : Table) (col numBuckets mcvLimit epoch : Nat) :
    let d := collectColumnDistribution t col numBuckets mcvLimit epoch
    (d.filterIsNullInterval).WF ∧
    (d.filterIsNullInterval).Contains (t.filter (test (.isNull (.col col)))).length := by
  dsimp only [collectColumnDistribution, ColumnDistribution.filterIsNullInterval,
    StatProvenance.isExactFresh]
  simp only [beq_self_eq_true, Bool.not_false, Bool.and_self, ↓reduceIte, filter_isNull_length]
  exact ⟨CardInterval.exact_wf _, CardInterval.exact_contains _⟩

theorem collectColumnDistribution_filterEq_sound
    (t : Table) (col numBuckets mcvLimit epoch : Nat) (v : Cell) :
    let d := collectColumnDistribution t col numBuckets mcvLimit epoch
    (d.filterEqInterval v).WF ∧
    (d.filterEqInterval v).Contains (t.filter (test (.eq (.col col) (.lit v)))).length := by
  dsimp only [collectColumnDistribution, ColumnDistribution.filterEqInterval,
    StatProvenance.isExactFresh]
  rw [filter_eq_length]
  by_cases hv : v = .null
  · subst hv
    simp only [↓reduceIte, collectFreqs_lookup]
    exact ⟨CardInterval.exact_wf 0, CardInterval.exact_contains 0⟩
  · simp only [hv, ↓reduceIte, beq_self_eq_true, Bool.not_false, Bool.and_self]
    exact ⟨CardInterval.exact_wf _, CardInterval.exact_contains _⟩

theorem collectColumnDistribution_filterGt_sound
    (t : Table) (col numBuckets mcvLimit epoch : Nat) (hk : 0 < numBuckets) (c : ℚ) :
    let d := collectColumnDistribution t col numBuckets mcvLimit epoch
    (d.filterGtInterval c).WF ∧
    (d.filterGtInterval c).Contains (t.filter (test (.gt (.col col) (.lit (.num c))))).length := by
  dsimp only [collectColumnDistribution, ColumnDistribution.filterGtInterval,
    StatProvenance.isExactFresh, intersectHistInterval]
  simp only [beq_self_eq_true, Bool.not_false, Bool.and_self, ↓reduceIte]
  have hW := (buildEquiWidth_represents (numericValues t col) numBuckets hk).table_filter_gt_interval c
  have hD := (buildEquiDepth_represents (numericValues t col) numBuckets hk).table_filter_gt_interval c
  refine ⟨CardInterval.intersect_wf _ _ _, ?_⟩
  exact CardInterval.intersect_contains
    (CardInterval.ofBounds_contains hW.1 hW.2)
    (CardInterval.ofBounds_contains hD.1 hD.2)
    _

theorem collectColumnDistribution_filterLt_sound
    (t : Table) (col numBuckets mcvLimit epoch : Nat) (hk : 0 < numBuckets) (c : ℚ) :
    let d := collectColumnDistribution t col numBuckets mcvLimit epoch
    (d.filterLtInterval c).WF ∧
    (d.filterLtInterval c).Contains (t.filter (test (.gt (.lit (.num c)) (.col col)))).length := by
  dsimp only [collectColumnDistribution, ColumnDistribution.filterLtInterval,
    StatProvenance.isExactFresh, intersectHistInterval]
  simp only [beq_self_eq_true, Bool.not_false, Bool.and_self, ↓reduceIte]
  have hW := (buildEquiWidth_represents (numericValues t col) numBuckets hk).table_filter_lt_interval c
  have hD := (buildEquiDepth_represents (numericValues t col) numBuckets hk).table_filter_lt_interval c
  refine ⟨CardInterval.intersect_wf _ _ _, ?_⟩
  exact CardInterval.intersect_contains
    (CardInterval.ofBounds_contains hW.1 hW.2)
    (CardInterval.ofBounds_contains hD.1 hD.2)
    _

theorem collectColumnDistribution_equiJoin_sound
    (l r : Table) (w1 c1 c2 numBuckets mcvLimit epoch : Nat)
    (hw1 : ∀ a ∈ l, a.length = w1) (hc1 : c1 < w1) :
    let dl := collectColumnDistribution l c1 numBuckets mcvLimit epoch
    let dr := collectColumnDistribution r c2 numBuckets mcvLimit epoch
    (dl.equiJoinInterval dr).WF ∧
    (dl.equiJoinInterval dr).Contains
      (joinRows .inner (.eq (.col c1) (.col (w1 + c2))) l r).length := by
  dsimp only [collectColumnDistribution, ColumnDistribution.equiJoinInterval,
    StatProvenance.isExactFresh]
  simp only [beq_self_eq_true, Bool.not_false, Bool.and_self, ↓reduceIte]
  rw [inner_equijoin_length l r w1 c1 c2 hw1 hc1]
  exact ⟨CardInterval.exact_wf _, CardInterval.exact_contains _⟩

/-!
## Composite (Multi-Column) Distributions, Correlation, and Extended Stats (`cost.extended-stats`)
-/

def rowTuple (cols : List Nat) (r : Row) : Row :=
  cols.map (Row.atCol r)

def nonNullTuples (t : Table) (cols : List Nat) : List Row :=
  (t.map (rowTuple cols)).filter fun tup => tup.all (· != .null)

def collectCompositeFreqs (t : Table) (cols : List Nat) : List (Row × Nat) :=
  buildFreqTable (nonNullTuples t cols)

def compositeNDV (t : Table) (cols : List Nat) : Nat :=
  (collectCompositeFreqs t cols).length

structure CompositeDistribution where
  cols : List Nat
  rowCount : Nat
  nonNullTupleCount : Nat
  ndv : Nat
  frequencies : List (Row × Nat)
  provenance : StatProvenance := {}
  deriving Repr, DecidableEq

def collectCompositeDistribution (t : Table) (cols : List Nat) (epoch : Nat := 0) :
    CompositeDistribution :=
  let freqs := collectCompositeFreqs t cols
  { cols := cols
    rowCount := t.length
    nonNullTupleCount := (nonNullTuples t cols).length
    ndv := freqs.length
    frequencies := freqs
    provenance := { method := .exact, epoch := epoch, stale := false } }

/-- Independence-based estimate for conjunctive equality `c1 = v1 ∧ c2 = v2` from single-column
frequencies. Accurate under column independence; underestimates on positively correlated columns. -/
def independenceConjEqEstimate (d1 d2 : ColumnDistribution) (v1 v2 : Cell) : Nat :=
  if d1.rowCount = 0 then 0
  else (freqLookup d1.frequencies v1 * freqLookup d2.frequencies v2) / d1.rowCount

/-- Functional dependency degree in basis points (`0..10000`) for `det → dep` over non-NULL pairs.
Equals `10000` iff every non-NULL value of `det` maps to a unique non-NULL value of `dep`. -/
def fdDegreeBp (t : Table) (det dep : Nat) : Nat :=
  let pairs := nonNullTuples t [det, dep]
  if pairs.isEmpty then 10000
  else
    let freqs := buildFreqTable pairs
    let detKeys := (freqs.map fun p => Row.atCol p.1 0).dedup
    let consistent := (detKeys.map fun k =>
      maxFreq (freqs.filter fun p => decide (Row.atCol p.1 0 = k))).sum
    (consistent * 10000) / pairs.length

theorem compositeNDV_le_nonNullTupleCount (t : Table) (cols : List Nat) :
    compositeNDV t cols ≤ (nonNullTuples t cols).length := by
  unfold compositeNDV collectCompositeFreqs
  rw [← freqSum_buildFreqTable (nonNullTuples t cols)]
  exact length_le_freqSum_of_pos (buildFreqTable_pos (nonNullTuples t cols))

private theorem nodup_subset_length_le {α : Type} [DecidableEq α] {xs ys : List α}
    (hnd : xs.Nodup) (hsub : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a rest ih =>
    simp only [List.nodup_cons] at hnd
    have ha : a ∈ ys := hsub a (List.mem_cons_self ..)
    have hrest_sub : ∀ x ∈ rest, x ∈ ys.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => hnd.1 (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem _ hx))
    have hlen_erase : (ys.erase a).length + 1 = ys.length := by
      rw [List.length_erase_of_mem ha]
      have hpos : 0 < ys.length := List.length_pos_of_mem ha
      omega
    have hle := ih hnd.2 hrest_sub
    simp only [List.length_cons]
    omega

/-- Joint NDV of two columns never exceeds the product of their individual non-NULL NDVs
(the independence upper bound). -/
theorem compositeNDV_pair_le_prod (t : Table) (c1 c2 : Nat) :
    compositeNDV t [c1, c2] ≤ nonNullNDV t c1 * nonNullNDV t c2 := by
  unfold compositeNDV collectCompositeFreqs
  rw [buildFreqTable_length_eq_dedup, nonNullNDV_eq_dedup, nonNullNDV_eq_dedup]
  set u1 := (nonNullCells t c1).dedup
  set u2 := (nonNullCells t c2).dedup
  set prod := u1.flatMap fun a => u2.map fun b => [a, b]
  have hprod_len : prod.length = u1.length * u2.length := by
    unfold prod
    clear prod
    induction u1 with
    | nil => simp
    | cons a rest ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, ih]
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
  rw [← hprod_len]
  apply nodup_subset_length_le (List.nodup_dedup _)
  intro tup htup
  rw [List.mem_dedup] at htup
  unfold nonNullTuples at htup
  rcases List.mem_filter.mp htup with ⟨hmap, hall⟩
  rcases List.mem_map.mp hmap with ⟨r, hr, rfl⟩
  simp only [rowTuple, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true,
    Bool.and_eq_true, bne_iff_ne] at hall
  have h1 : Row.atCol r c1 ∈ u1 := by
    rw [List.mem_dedup]
    unfold nonNullCells columnCells
    exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨r, hr, rfl⟩, by simp [hall.1]⟩
  have h2 : Row.atCol r c2 ∈ u2 := by
    rw [List.mem_dedup]
    unfold nonNullCells columnCells
    exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨r, hr, rfl⟩, by simp [hall.2]⟩
  unfold prod
  exact List.mem_flatMap.mpr ⟨Row.atCol r c1, h1, List.mem_map.mpr ⟨Row.atCol r c2, h2, rfl⟩⟩

/-- Exact conjunctive equality cardinality matches `collectCompositeFreqs` on `[c1, c2]`. -/
theorem filter_conjEq_length (t : Table) (c1 c2 : Nat) (v1 v2 : Cell) :
    (t.filter (test (.and (.eq (.col c1) (.lit v1)) (.eq (.col c2) (.lit v2))))).length =
      if v1 = .null ∨ v2 = .null then 0
      else freqLookup (collectCompositeFreqs t [c1, c2]) [v1, v2] := by
  unfold collectCompositeFreqs
  rw [freqLookup_buildFreqTable]
  unfold nonNullTuples
  induction t with
  | nil => simp
  | cons r rs ih =>
    simp only [List.filter_cons, List.map_cons, rowTuple, List.map_nil, test_and]
    rw [test_eq_col_lit, test_eq_col_lit]
    by_cases hnull : v1 = .null ∨ v2 = .null
    · simp only [hnull, ↓reduceIte] at ih ⊢
      have hfalse :
          (decide (Row.atCol r c1 ≠ .null ∧ Row.atCol r c1 = v1) &&
           decide (Row.atCol r c2 ≠ .null ∧ Row.atCol r c2 = v2)) = false := by
        rcases hnull with rfl | rfl <;> simp
      rw [hfalse]
      exact ih
    · push_neg at hnull
      rcases hnull with ⟨hv1, hv2⟩
      have hnotor : ¬ (v1 = .null ∨ v2 = .null) := by tauto
      simp only [hnotor, ↓reduceIte] at ih ⊢
      by_cases hall : Row.atCol r c1 ≠ .null ∧ Row.atCol r c2 ≠ .null
      · have hallb : ([Row.atCol r c1, Row.atCol r c2].all (· != .null)) = true := by
          simp [hall.1, hall.2]
        rw [hallb]
        simp only [↓reduceIte]
        by_cases heq : Row.atCol r c1 = v1 ∧ Row.atCol r c2 = v2
        · have hpair : [Row.atCol r c1, Row.atCol r c2] = [v1, v2] := by simp [heq.1, heq.2]
          simp [hv1, hv2, hall.1, hall.2, heq.1, heq.2, hpair, List.count_cons_self, ih]
        · have hne : [Row.atCol r c1, Row.atCol r c2] ≠ [v1, v2] := by
            intro h; simp at h; exact heq h
          have hfalse : (decide (Row.atCol r c1 ≠ .null ∧ Row.atCol r c1 = v1) &&
              decide (Row.atCol r c2 ≠ .null ∧ Row.atCol r c2 = v2)) = false := by
            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, not_and]
            by_cases h1 : Row.atCol r c1 = v1
            · right; intro _; intro h2; exact heq ⟨h1, h2⟩
            · left; intro _; exact h1
          rw [hfalse]
          simp [List.count_cons, beq_iff_eq, Ne.symm hne, ih]
          exact fun h1 h2 => heq ⟨h1,h2⟩
      · have hallb : ([Row.atCol r c1, Row.atCol r c2].all (· != .null)) = false := by
          simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_false_iff,
            bne_eq_false_iff_eq]
          tauto
        rw [hallb]
        have hfalse : (decide (Row.atCol r c1 ≠ .null ∧ Row.atCol r c1 = v1) &&
            decide (Row.atCol r c2 ≠ .null ∧ Row.atCol r c2 = v2)) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, not_and]
          tauto
        rw [hfalse]
        simpa using ih

def rowBoundProperty (s : Stats) : DAG.Property CardBound :=
  DAG.cardProperty (fun name => CardBound.exact (s.rows name))

theorem rowBoundProperty_correct (s : Stats) (db : DB)
    (hdb : ∀ name, (db name).length = s.rows name) (g : DAG.Graph) (i : Nat) :
    (DAG.read (DAG.tabulate (rowBoundProperty s).derive g) i).holds
      (DAG.read (DAG.tables db g) i) := by
  apply (rowBoundProperty s).correct
  intro name
  change (CardBound.exact (s.rows name)).holds (db name)
  rw [← hdb name]
  exact CardBound.holds_exact _


structure TableProfile where
  name : String
  rowCount : Nat
  columns : Nat → ColumnDistribution
  provenance : StatProvenance := {}

def collectTableProfile (name : String) (t : Table) (numBuckets : Nat := 8)
    (mcvLimit : Nat := 10) (epoch : Nat := 0) : TableProfile :=
  { name := name
    rowCount := t.length
    columns := fun col => collectColumnDistribution t col numBuckets mcvLimit epoch
    provenance := { method := .exact, epoch := epoch, stale := false } }

/-- Update a `Stats` record with row counts and `ColumnStats` from a `TableProfile`. -/
def TableProfile.applyToStats (p : TableProfile) (base : Stats) : Stats :=
  { base with
    rows := fun n => if n = p.name then p.rowCount else base.rows n
    columns := fun n c => if n = p.name then (p.columns c).toColumnStats else base.columns n c }

theorem TableProfile.other_source (p : TableProfile) (s : Stats) (n : String) (h : n ≠ p.name) :
    (p.applyToStats s).rows n = s.rows n ∧ (p.applyToStats s).columns n = s.columns n := by
  constructor
  · simp [applyToStats, h]
  · funext i
    simp [applyToStats, h]

end SummonDB.Statistics
