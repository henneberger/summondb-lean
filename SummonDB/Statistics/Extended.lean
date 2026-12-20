import SummonDB.Statistics.AliasPropagation

namespace SummonDB.Statistics

/-!
# Extended Statistics: Composite Keys, Conditional Selectivity, Correlation, FDs, Grouping & Joins

Covers `cost.extended-stats`:
- Certified conjunctive equality intervals from `CompositeDistribution`
- Conditional selectivity `P(c2 = v2 | c1 = v1)` in basis points
- Functional-dependency-blended conjunctive estimation and exact FD NDV collapse
- Machine-checked proof that positive correlation causes independence estimation to underestimate
- Composite-key `GROUP BY` cardinality intervals accounting for NULL-containing grouping tuples
- Composite-key equijoin cardinality intervals with containment-uniform fallback
-/

/-!
## Conjunctive Equality & Conditional Selectivity
-/

def CompositeDistribution.conjEqInterval (cd : CompositeDistribution) (v1 v2 : Cell) : CardInterval :=
  if v1 = .null ∨ v2 = .null then CardInterval.exact 0
  else if cd.provenance.isExactFresh then
    CardInterval.exact (freqLookup cd.frequencies [v1, v2])
  else
    let uniform := if cd.ndv = 0 then 0 else cd.nonNullTupleCount / cd.ndv
    CardInterval.ofBounds 0 uniform cd.nonNullTupleCount

theorem collectCompositeDistribution_conjEq_sound
    (t : Table) (c1 c2 epoch : Nat) (v1 v2 : Cell) :
    let cd := collectCompositeDistribution t [c1, c2] epoch
    (cd.conjEqInterval v1 v2).WF ∧
    (cd.conjEqInterval v1 v2).Contains
      (t.filter (test (.and (.eq (.col c1) (.lit v1)) (.eq (.col c2) (.lit v2))))).length := by
  dsimp only [collectCompositeDistribution, CompositeDistribution.conjEqInterval,
    StatProvenance.isExactFresh]
  rw [filter_conjEq_length]
  by_cases hnull : v1 = .null ∨ v2 = .null
  · simp only [hnull, ↓reduceIte]
    exact ⟨CardInterval.exact_wf 0, CardInterval.exact_contains 0⟩
  · simp only [hnull, ↓reduceIte, beq_self_eq_true, Bool.not_false, Bool.and_self]
    exact ⟨CardInterval.exact_wf _, CardInterval.exact_contains _⟩

/-- Empirical conditional selectivity `P(c2 = v2 | c1 = v1)` in basis points (`0..10000`). -/
def conditionalSelectivityBp (cd : CompositeDistribution) (d1 : ColumnDistribution)
    (v1 v2 : Cell) : Nat :=
  let n1 := freqLookup d1.frequencies v1
  if n1 = 0 then 0
  else min 10000 ((freqLookup cd.frequencies [v1, v2] * 10000) / n1)

theorem conditionalSelectivityBp_le (cd : CompositeDistribution) (d1 : ColumnDistribution)
    (v1 v2 : Cell) : conditionalSelectivityBp cd d1 v1 v2 ≤ 10000 := by
  unfold conditionalSelectivityBp
  dsimp only
  split
  · exact Nat.zero_le _
  · exact Nat.min_le_left _ _

/-!
## Functional-Dependency-Blended Conjunctive Estimation
-/

/-- Blend independence estimate and most-selective bound using functional-dependency degree
`fdDegBp` in basis points (`0..10000`). At `0`, reduces to independence; at `10000`, reduces
to `min(freq(v1), freq(v2))`. -/
def fdBlendedConjEqEstimate (d1 d2 : ColumnDistribution) (fdDegBp : Nat) (v1 v2 : Cell) : Nat :=
  let f1 := freqLookup d1.frequencies v1
  let f2 := freqLookup d2.frequencies v2
  let mostSel := min f1 f2
  let indep := independenceConjEqEstimate d1 d2 v1 v2
  let deg := min 10000 fdDegBp
  (deg * mostSel + (10000 - deg) * indep) / 10000

theorem fdBlendedConjEqEstimate_deg_zero (d1 d2 : ColumnDistribution) (v1 v2 : Cell) :
    fdBlendedConjEqEstimate d1 d2 0 v1 v2 = independenceConjEqEstimate d1 d2 v1 v2 := by
  unfold fdBlendedConjEqEstimate
  simp only [Nat.min_eq_right (Nat.zero_le 10000), Nat.zero_mul, Nat.zero_add, Nat.sub_zero]
  exact Nat.mul_div_right _ (by decide)

theorem fdBlendedConjEqEstimate_deg_full (d1 d2 : ColumnDistribution) (v1 v2 : Cell) :
    fdBlendedConjEqEstimate d1 d2 10000 v1 v2 =
      min (freqLookup d1.frequencies v1) (freqLookup d2.frequencies v2) := by
  unfold fdBlendedConjEqEstimate
  simp only [Nat.min_self, Nat.sub_self, Nat.zero_mul, Nat.add_zero]
  exact Nat.mul_div_right _ (by decide)

theorem independenceConjEqEstimate_le_min {d1 d2 : ColumnDistribution} {v1 v2 : Cell}
    (h1 : freqLookup d1.frequencies v1 ≤ d1.rowCount)
    (h2 : freqLookup d2.frequencies v2 ≤ d1.rowCount) :
    independenceConjEqEstimate d1 d2 v1 v2 ≤
      min (freqLookup d1.frequencies v1) (freqLookup d2.frequencies v2) := by
  unfold independenceConjEqEstimate
  by_cases hr : d1.rowCount = 0
  · simp [hr]
  · simp only [hr, ↓reduceIte]
    have hpos : 0 < d1.rowCount := Nat.pos_of_ne_zero hr
    apply Nat.le_min.mpr
    constructor
    · exact Nat.div_le_of_le_mul (by
        rw [Nat.mul_comm]
        exact Nat.mul_le_mul_right _ h2)
    · exact Nat.div_le_of_le_mul (by
        exact Nat.mul_le_mul_right _ h1)

theorem fdBlendedConjEqEstimate_between {d1 d2 : ColumnDistribution} {v1 v2 : Cell}
    (fdDegBp : Nat)
    (h1 : freqLookup d1.frequencies v1 ≤ d1.rowCount)
    (h2 : freqLookup d2.frequencies v2 ≤ d1.rowCount) :
    independenceConjEqEstimate d1 d2 v1 v2 ≤ fdBlendedConjEqEstimate d1 d2 fdDegBp v1 v2 ∧
    fdBlendedConjEqEstimate d1 d2 fdDegBp v1 v2 ≤
      min (freqLookup d1.frequencies v1) (freqLookup d2.frequencies v2) := by
  have hind := independenceConjEqEstimate_le_min h1 h2
  unfold fdBlendedConjEqEstimate
  dsimp only
  set mostSel := min (freqLookup d1.frequencies v1) (freqLookup d2.frequencies v2)
  set indep := independenceConjEqEstimate d1 d2 v1 v2
  set deg := min 10000 fdDegBp
  have hdeg : deg ≤ 10000 := Nat.min_le_left _ _
  constructor
  · apply (Nat.le_div_iff_mul_le (by decide : 0 < 10000)).mpr
    have hmul : deg * indep ≤ deg * mostSel := Nat.mul_le_mul_left deg hind
    have hsplit : indep * 10000 = deg * indep + (10000 - deg) * indep := by
      rw [← Nat.add_mul, Nat.add_sub_of_le hdeg, Nat.mul_comm]
    omega
  · apply Nat.div_le_of_le_mul
    have hmul : (10000 - deg) * indep ≤ (10000 - deg) * mostSel :=
      Nat.mul_le_mul_left (10000 - deg) hind
    have hsplit : 10000 * mostSel = deg * mostSel + (10000 - deg) * mostSel := by
      rw [← Nat.add_mul, Nat.add_sub_of_le hdeg]
    omega

/-!
## Exact Functional Dependency NDV Collapse & Correlation Underestimation
-/

/-- Exact functional dependency `det → dep` over non-NULL pairs in `t`. -/
def ExactFD (t : Table) (det dep : Nat) : Prop :=
  ∀ r1 ∈ t, ∀ r2 ∈ t,
    Row.atCol r1 det ≠ .null → Row.atCol r1 dep ≠ .null →
    Row.atCol r2 det ≠ .null → Row.atCol r2 dep ≠ .null →
    Row.atCol r1 det = Row.atCol r2 det → Row.atCol r1 dep = Row.atCol r2 dep

private theorem nodup_map_inj_length_le {α β : Type} [DecidableEq β]
    {xs : List α} {ys : List β} (f : α → β)
    (hnd : xs.Nodup)
    (hinj : ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b)
    (hsub : ∀ a ∈ xs, f a ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a rest ih =>
    simp only [List.nodup_cons] at hnd
    have ha : f a ∈ ys := hsub a (List.mem_cons_self ..)
    have hrest_sub : ∀ x ∈ rest, f x ∈ ys.erase (f a) := by
      intro x hx
      have hne : f x ≠ f a := by
        intro heq
        have hxa : x = a := hinj x (List.mem_cons_of_mem _ hx) a (List.mem_cons_self ..) heq
        exact hnd.1 (hxa ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem _ hx))
    have hlen_erase : (ys.erase (f a)).length + 1 = ys.length := by
      rw [List.length_erase_of_mem ha]
      have hpos : 0 < ys.length := List.length_pos_of_mem ha
      omega
    have hle := ih hnd.2
      (fun x hx y hy hxy => hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) hxy)
      hrest_sub
    simp only [List.length_cons]
    omega

/-- Under an exact functional dependency `det → dep`, joint NDV collapses to at most `nonNullNDV t det`. -/
theorem compositeNDV_le_det_of_exactFD {t : Table} {det dep : Nat} (hfd : ExactFD t det dep) :
    compositeNDV t [det, dep] ≤ nonNullNDV t det := by
  unfold compositeNDV collectCompositeFreqs
  rw [buildFreqTable_length_eq_dedup, nonNullNDV_eq_dedup]
  apply nodup_map_inj_length_le (fun tup => Row.atCol tup 0) (List.nodup_dedup _)
  · intro a ha b hb heq
    rw [List.mem_dedup] at ha hb
    rcases List.mem_filter.mp ha with ⟨hma, halla⟩
    rcases List.mem_map.mp hma with ⟨r1, hr1, rfl⟩
    rcases List.mem_filter.mp hb with ⟨hmb, hallb⟩
    rcases List.mem_map.mp hmb with ⟨r2, hr2, rfl⟩
    simp only [rowTuple, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true, bne_iff_ne] at halla hallb
    have heq' : Row.atCol r1 det = Row.atCol r2 det := by
      simpa [rowTuple, Row.atCol] using heq
    have hdep := hfd r1 hr1 r2 hr2 halla.1 halla.2 hallb.1 hallb.2 heq'
    simp [rowTuple, heq', hdep]
  · intro a ha
    rw [List.mem_dedup] at ha ⊢
    rcases List.mem_filter.mp ha with ⟨hma, halla⟩
    rcases List.mem_map.mp hma with ⟨r1, hr1, rfl⟩
    simp only [rowTuple, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true, bne_iff_ne] at halla
    have hfst : Row.atCol (rowTuple [det, dep] r1) 0 = Row.atCol r1 det := rfl
    rw [hfst]
    unfold nonNullCells columnCells
    exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨r1, hr1, rfl⟩, by simp [halla.1]⟩

/-- Perfect positive correlation (`c1 = c2` on every row): actual conjunctive equality cardinality
equals `freq(v)` and is always `≥` the independence estimate. -/
theorem perfectCorrelation_conjEq_ge_indep (t : Table) (c1 c2 numBuckets mcvLimit epoch : Nat)
    (hcorr : ∀ r ∈ t, Row.atCol r c1 = Row.atCol r c2) (v : Cell) :
    let d1 := collectColumnDistribution t c1 numBuckets mcvLimit epoch
    let d2 := collectColumnDistribution t c2 numBuckets mcvLimit epoch
    independenceConjEqEstimate d1 d2 v v ≤
      (t.filter (test (.and (.eq (.col c1) (.lit v)) (.eq (.col c2) (.lit v))))).length := by
  have hfilt :
      t.filter (test (.and (.eq (.col c1) (.lit v)) (.eq (.col c2) (.lit v)))) =
      t.filter (test (.eq (.col c1) (.lit v))) := by
    apply List.filter_congr
    intro r hr
    simp only [test_and, test_eq_col_lit, hcorr r hr, Bool.and_self]
  rw [hfilt, filter_eq_length]
  have hcols : columnCells t c1 = columnCells t c2 := by
    unfold columnCells
    exact List.map_congr_left hcorr
  have hfreq_eq : collectFreqs t c2 = collectFreqs t c1 := by
    unfold collectFreqs nonNullCells
    rw [hcols]
  have hle1 : freqLookup (collectFreqs t c1) v ≤ t.length := by
    rw [← filter_eq_length]
    exact List.length_filter_le _ _
  have hle2 : freqLookup (collectFreqs t c2) v ≤ t.length := by
    rw [hfreq_eq]; exact hle1
  have hmin := independenceConjEqEstimate_le_min (d1 := collectColumnDistribution t c1 numBuckets mcvLimit epoch)
    (d2 := collectColumnDistribution t c2 numBuckets mcvLimit epoch) (v1 := v) (v2 := v) hle1 hle2
  have hsame : min (freqLookup (collectFreqs t c1) v) (freqLookup (collectFreqs t c2) v) =
      freqLookup (collectFreqs t c1) v := by
    rw [hfreq_eq, Nat.min_self]
  simpa [collectColumnDistribution, hsame] using hmin

/-!
## Composite-Key `GROUP BY` Cardinality Bounds (NULL-Group Aware)
-/

/-- Exact distinct grouping key tuples in `t` for `GROUP BY cols` (NULLs group together). -/
def groupByTuples (t : Table) (cols : List Nat) : List Row :=
  (t.map (rowTuple cols)).dedup

theorem groupByTuples_length_le_rows (t : Table) (cols : List Nat) :
    (groupByTuples t cols).length ≤ t.length := by
  unfold groupByTuples
  calc
    (t.map (rowTuple cols)).dedup.length ≤ (t.map (rowTuple cols)).length :=
      List.Sublist.length_le (List.dedup_sublist _)
    _ = t.length := List.length_map ..

theorem compositeNDV_le_groupByTuples (t : Table) (cols : List Nat) :
    compositeNDV t cols ≤ (groupByTuples t cols).length := by
  unfold compositeNDV collectCompositeFreqs groupByTuples nonNullTuples
  rw [buildFreqTable_length_eq_dedup]
  apply nodup_map_inj_length_le id (List.nodup_dedup _) (fun _ _ _ _ h => h)
  intro tup htup
  rw [List.mem_dedup] at htup ⊢
  exact (List.mem_filter.mp htup).1

/-- Every grouping key tuple is either all-non-NULL (counted by `compositeNDV`) or contains at
least one NULL (at most `t.length - (nonNullTuples t cols).length` rows). -/
theorem groupByTuples_length_le_compositeNDV_add_nullTuples (t : Table) (cols : List Nat) :
    (groupByTuples t cols).length ≤
      compositeNDV t cols + (t.length - (nonNullTuples t cols).length) := by
  unfold groupByTuples compositeNDV collectCompositeFreqs nonNullTuples
  rw [buildFreqTable_length_eq_dedup]
  set tups := t.map (rowTuple cols)
  set p := fun (tup : Row) => tup.all (· != .null)
  have hpart : (tups.filter p).length + (tups.filter (fun x => !p x)).length = tups.length := by
    induction tups with
    | nil => simp
    | cons x xs ih =>
      simp only [List.filter_cons, List.length_cons]
      cases p x <;> simp <;> omega
  have hlen_tups : tups.length = t.length := List.length_map ..
  have hnull_len : (tups.filter (fun x => !p x)).length = t.length - (tups.filter p).length := by
    omega
  rw [← hnull_len]
  have hsub : ∀ x ∈ tups.dedup, x ∈ (tups.filter p).dedup ++ (tups.filter (fun y => !p y)) := by
    intro x hx
    rw [List.mem_dedup] at hx
    rw [List.mem_append, List.mem_dedup, List.mem_filter, List.mem_filter]
    cases hp : p x
    · right; exact ⟨hx, by simp [hp]⟩
    · left; exact ⟨hx, rfl⟩
  have hle := nodup_map_inj_length_le id (List.nodup_dedup tups) (fun _ _ _ _ h => h) hsub
  simpa [List.length_append] using hle

/-- Certified `GROUP BY cols` cardinality interval using exact composite distribution when fresh,
falling back to product-of-NDVs capped at `rowCount`. -/
def groupByInterval (rowCount : Nat) (cd? : Option CompositeDistribution)
    (colNdvs : List Nat) : CardInterval :=
  match cd? with
  | some cd =>
    if cd.provenance.isExactFresh then
      let nullTuples := cd.rowCount - cd.nonNullTupleCount
      let hi := min cd.rowCount (cd.ndv + nullTuples)
      let est := if 0 < nullTuples then min hi (cd.ndv + 1) else cd.ndv
      CardInterval.ofBounds cd.ndv est hi
    else
      let prod := colNdvs.foldl (· * ·) 1
      let est := min rowCount prod
      CardInterval.ofBounds (if rowCount = 0 then 0 else 1) est rowCount
  | none =>
    let prod := colNdvs.foldl (· * ·) 1
    let est := min rowCount prod
    CardInterval.ofBounds (if rowCount = 0 then 0 else 1) est rowCount

theorem groupByInterval_wf (rowCount : Nat) (cd? : Option CompositeDistribution)
    (colNdvs : List Nat) : (groupByInterval rowCount cd? colNdvs).WF := by
  unfold groupByInterval
  cases cd? with
  | none => exact CardInterval.ofBounds_wf _ _ _
  | some cd =>
    by_cases h : cd.provenance.isExactFresh = true
    · simp only [h, ↓reduceIte]; exact CardInterval.ofBounds_wf _ _ _
    · simp only [h, ↓reduceIte]; exact CardInterval.ofBounds_wf _ _ _

theorem groupByInterval_exact_sound (t : Table) (cols : List Nat) (epoch : Nat)
    (colNdvs : List Nat) :
    let cd := collectCompositeDistribution t cols epoch
    let iv := groupByInterval t.length (some cd) colNdvs
    iv.WF ∧ iv.Contains (groupByTuples t cols).length := by
  dsimp only [collectCompositeDistribution, groupByInterval, StatProvenance.isExactFresh]
  simp only [beq_self_eq_true, Bool.not_false, Bool.and_self, ↓reduceIte]
  refine ⟨CardInterval.ofBounds_wf _ _ _, ?_⟩
  apply CardInterval.ofBounds_contains
  · exact compositeNDV_le_groupByTuples t cols
  · exact Nat.le_min.mpr
      ⟨groupByTuples_length_le_rows t cols,
       groupByTuples_length_le_compositeNDV_add_nullTuples t cols⟩

/-!
## Composite-Key Equijoin Cardinality Interval
-/

/-- Multi-column inner equijoin interval from two `CompositeDistribution`s: exact inner product
when both are exact and fresh, otherwise containment-uniform fallback bounded by
`l.nonNullTupleCount * r.nonNullTupleCount`. -/
def CompositeDistribution.equiJoinInterval (l r : CompositeDistribution) : CardInterval :=
  if l.provenance.isExactFresh && r.provenance.isExactFresh then
    CardInterval.exact (freqInnerProduct l.frequencies r.frequencies)
  else
    let denom := max l.ndv r.ndv
    let est := if denom = 0 then 0 else (l.nonNullTupleCount * r.nonNullTupleCount) / denom
    CardInterval.ofBounds 0 est (l.nonNullTupleCount * r.nonNullTupleCount)

theorem CompositeDistribution.equiJoinInterval_wf (l r : CompositeDistribution) :
    (l.equiJoinInterval r).WF := by
  unfold CompositeDistribution.equiJoinInterval
  split
  · exact CardInterval.exact_wf _
  · exact CardInterval.ofBounds_wf _ _ _

/-- Provenance preservation for collected joint statistics. -/
theorem collectCompositeDistribution_provenance (t : Table) (cols : List Nat) (epoch : Nat) :
    (collectCompositeDistribution t cols epoch).provenance =
      { method := .exact, epoch := epoch, stale := false } := rfl

/-- Unverified (sampled or stale) joint statistics never claim exact conjunctive bounds
on non-NULL literals; they fall back to `[0, uniform, nonNullTupleCount]`. -/
theorem CompositeDistribution.unverified_conjEq_wide {cd : CompositeDistribution}
    (h : cd.provenance.isExactFresh = false) {v1 v2 : Cell}
    (hv1 : v1 ≠ .null) (hv2 : v2 ≠ .null) :
    (cd.conjEqInterval v1 v2).lower = 0 ∧
    (cd.conjEqInterval v1 v2).upper = cd.nonNullTupleCount := by
  have hnot : ¬ (v1 = .null ∨ v2 = .null) := by tauto
  simp [CompositeDistribution.conjEqInterval, hnot, h, CardInterval.ofBounds]

/-- Unverified (sampled or stale) joint statistics never claim exact equijoin bounds;
they fall back to `[0, uniform, l.nonNullTupleCount * r.nonNullTupleCount]`. -/
theorem CompositeDistribution.unverified_equiJoin_wide {l r : CompositeDistribution}
    (h : l.provenance.isExactFresh = false ∨ r.provenance.isExactFresh = false) :
    (l.equiJoinInterval r).lower = 0 ∧
    (l.equiJoinInterval r).upper = l.nonNullTupleCount * r.nonNullTupleCount := by
  have hboth : (l.provenance.isExactFresh && r.provenance.isExactFresh) = false := by
    rcases h with hl | hr
    · simp [hl]
    · simp [hr]
  simp [CompositeDistribution.equiJoinInterval, hboth, CardInterval.ofBounds]

end SummonDB.Statistics
