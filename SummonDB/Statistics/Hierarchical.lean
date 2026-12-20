import SummonDB.Statistics.Profile
import SummonDB.Statistics.Distributions
import SummonDB.Statistics.Histogram
import SummonDB.Statistics.Frequency
import SummonDB.Statistics.ZoneSummary

namespace SummonDB.Statistics


/-!
# Hierarchical Statistics (#1–#6)

This module formalizes hierarchical table, partition, and fragment statistics on top of
`SummonDB.Statistics.{Profile,Distributions,Histogram,Frequency}` and
`SummonDB.Storage.Pruning.FragmentDatas`:

1. **Partition-level distributions & identity** (`PartitionId`, `PartitionDistribution`,
   identity-aware pruning, partition-level rollup and NDV bounds)
2. **Fragment-level distributions** (`FragmentDistribution`, segment-backed statistics,
   zone-map-assisted pruning, segment-list rollup)
3. **Conditional distributions within fragments** (`ConditionalFragmentDistribution`,
   exact/certified conjunctive filter bounds, selectivity and NDV monotonicity)
4. **Fragment overlap and disjointness estimation** (`zoneRangeDisjoint`,
   `FragmentOverlapSummary`, exact equi-join zero & NDV additivity under disjointness,
   certified merged-NDV intervals)
5. **Fragment population and occupancy/density** (`FragmentOccupancy`,
   `FragmentPopulationSummary`, basis-point occupancy/density bounds and row-count envelopes)
6. **Heterogeneous partition layouts** (`PartitionLayoutKind`, `HeterogeneousPartition`,
   `HeterogeneousTableLayout`, sound cardinality aggregation across mixed layouts/provenance)
-/

/-! ## General Helper Lemmas -/

private theorem cardInterval_add_wf {a b : CardInterval} (ha : a.WF) (hb : b.WF) :
    (CardInterval.add a b).WF :=
  ⟨Nat.add_le_add ha.1 hb.1, Nat.add_le_add ha.2 hb.2⟩

private theorem flatMap_eq_flatten_map {α β : Type} (f : α → List β) (xs : List α) :
    xs.flatMap f = (xs.map f).flatten := by
  induction xs with
  | nil => simp
  | cons x rest ih => simp [ih]

private theorem div_mul_le_of_le {a b k : Nat} (h : a ≤ b) :
    (a * k) / b ≤ k := by
  by_cases hb : b = 0
  · simp [hb]
  · exact Nat.div_le_of_le_mul (Nat.mul_le_mul_right k h)

private theorem filter_length_le_length {α : Type} (p : α → Bool) (xs : List α) :
    (xs.filter p).length ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    simp only [List.filter_cons, List.length_cons]
    cases p a <;> simp <;> omega

private theorem filter_flatten_length {α : Type} (p : α → Bool) (xss : List (List α)) :
    (xss.flatten.filter p).length = (xss.map fun xs => (xs.filter p).length).sum := by
  induction xss with
  | nil => simp
  | cons xs rest ih =>
    simp only [List.flatten_cons, List.filter_append, List.length_append, List.map_cons,
      List.sum_cons, ih]

private theorem filter_flatMap_length {α β : Type} (p : β → Bool) (f : α → List β) (xs : List α) :
    ((xs.flatMap f).filter p).length = (xs.map fun x => ((f x).filter p).length).sum := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.flatMap_cons, List.filter_append, List.length_append, List.map_cons,
      List.sum_cons, ih]

private theorem foldl_cardInterval_add_wf {α : Type} (xs : List α) (f : α → CardInterval)
    (acc : CardInterval) (hacc : acc.WF) (hf : ∀ x ∈ xs, (f x).WF) :
    (xs.foldl (fun a x => CardInterval.add a (f x)) acc).WF := by
  induction xs generalizing acc with
  | nil => simpa using hacc
  | cons x rest ih =>
    simp only [List.foldl_cons]
    apply ih
    · exact cardInterval_add_wf hacc (hf x (List.mem_cons_self ..))
    · intro y hy
      exact hf y (List.mem_cons_of_mem _ hy)

private theorem foldl_cardInterval_add_contains {α : Type} (xs : List α)
    (f : α → CardInterval) (g : α → Nat) (acc : CardInterval) (accN : Nat)
    (hacc : acc.Contains accN) (hf : ∀ x ∈ xs, (f x).Contains (g x)) :
    (xs.foldl (fun a x => CardInterval.add a (f x)) acc).Contains (accN + (xs.map g).sum) := by
  induction xs generalizing acc accN with
  | nil => simpa using hacc
  | cons x rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have hstep : (CardInterval.add acc (f x)).Contains (accN + g x) :=
      CardInterval.add_contains hacc (hf x (List.mem_cons_self ..))
    have hrec := ih (CardInterval.add acc (f x)) (accN + g x) hstep
      (fun y hy => hf y (List.mem_cons_of_mem _ hy))
    simpa [Nat.add_assoc] using hrec

private theorem nodup_subset_len_le {α : Type} [DecidableEq α] {xs ys : List α}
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

private theorem dedup_length_le_of_subset {α : Type} [DecidableEq α] {xs ys : List α}
    (hsub : ∀ x ∈ xs, x ∈ ys) : xs.dedup.length ≤ ys.dedup.length := by
  apply nodup_subset_len_le (List.nodup_dedup xs)
  intro x hx
  rw [List.mem_dedup] at hx ⊢
  exact hsub x hx

private theorem dedup_append_length_le {α : Type} [DecidableEq α] (xs ys : List α) :
    (xs ++ ys).dedup.length ≤ xs.dedup.length + ys.dedup.length := by
  have hlen : (xs.dedup ++ ys.dedup).length = xs.dedup.length + ys.dedup.length :=
    List.length_append ..
  rw [← hlen]
  apply nodup_subset_len_le (List.nodup_dedup (xs ++ ys))
  intro x hx
  rw [List.mem_dedup, List.mem_append] at hx
  rw [List.mem_append, List.mem_dedup, List.mem_dedup]
  exact hx

private theorem nonNullCells_append (t1 t2 : Table) (col : Nat) :
    nonNullCells (t1 ++ t2) col = nonNullCells t1 col ++ nonNullCells t2 col := by
  simp [nonNullCells, columnCells, List.map_append, List.filter_append]

private theorem nonNullCells_flatten (ts : List Table) (col : Nat) :
    nonNullCells ts.flatten col = (ts.map fun t => nonNullCells t col).flatten := by
  induction ts with
  | nil => simp [nonNullCells, columnCells]
  | cons t rest ih =>
    simp only [List.flatten_cons, nonNullCells_append, List.map_cons, ih]

private theorem nonNullNDV_le_of_subtable {t1 t2 : Table} {col : Nat}
    (hsub : ∀ r ∈ t1, r ∈ t2) : nonNullNDV t1 col ≤ nonNullNDV t2 col := by
  rw [nonNullNDV_eq_dedup, nonNullNDV_eq_dedup]
  apply dedup_length_le_of_subset
  intro c hc
  unfold nonNullCells columnCells at hc ⊢
  rcases List.mem_filter.mp hc with ⟨hmap, hne⟩
  rcases List.mem_map.mp hmap with ⟨r, hr, rfl⟩
  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨r, hsub r hr, rfl⟩, hne⟩

private theorem nonNullNDV_append_le (t1 t2 : Table) (col : Nat) :
    nonNullNDV (t1 ++ t2) col ≤ nonNullNDV t1 col + nonNullNDV t2 col := by
  rw [nonNullNDV_eq_dedup, nonNullNDV_eq_dedup, nonNullNDV_eq_dedup, nonNullCells_append]
  exact dedup_append_length_le (nonNullCells t1 col) (nonNullCells t2 col)

private theorem foldl_max_ge_init (xs : List Nat) (init : Nat) :
    init ≤ xs.foldl max init := by
  induction xs generalizing init with
  | nil => exact le_rfl
  | cons a rest ih =>
    simp only [List.foldl_cons]
    exact le_trans (Nat.le_max_left init a) (ih (max init a))

private theorem foldl_max_ge_mem (xs : List Nat) (init : Nat) :
    ∀ x ∈ xs, x ≤ xs.foldl max init := by
  induction xs generalizing init with
  | nil => simp
  | cons a rest ih =>
    intro x hx
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact le_trans (Nat.le_max_right init x) (foldl_max_ge_init rest (max init x))
    · exact ih (max init a) x hmem

private theorem foldl_max_le_of_all_le (xs : List Nat) (init bound : Nat)
    (hinit : init ≤ bound) (hall : ∀ x ∈ xs, x ≤ bound) :
    xs.foldl max init ≤ bound := by
  induction xs generalizing init with
  | nil => simpa using hinit
  | cons a rest ih =>
    simp only [List.foldl_cons]
    apply ih
    · exact Nat.max_le.mpr ⟨hinit, hall a (List.mem_cons_self ..)⟩
    · intro x hx
      exact hall x (List.mem_cons_of_mem _ hx)

private theorem lookup_mem {α β : Type} [BEq α] [LawfulBEq α]
    {xs : List (α × β)} {k : α} {v : β} (h : xs.lookup k = some v) : (k, v) ∈ xs := by
  induction xs with
  | nil => simp [List.lookup] at h
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    simp only [List.lookup] at h
    by_cases hk : k == k'
    · simp only [hk, ↓reduceIte, Option.some.injEq] at h
      have hkeq : k = k' := eq_of_beq hk
      subst hkeq; subst h
      exact List.mem_cons_self ..
    · simp only [hk, Bool.false_eq_true, ↓reduceIte] at h
      exact List.mem_cons_of_mem _ (ih h)

/-!
## #1 Partition-Level Distributions & Identity
-/

/-- Logical identity of a table partition, including optional partition-column bindings
`(col, val)` that hold for every row stored in the partition. -/
structure PartitionId where
  id : String
  keyValues : List (Nat × Cell) := []
  deriving Repr, DecidableEq

/-- Checks whether row `r` satisfies all partition-key bindings in `pid`. -/
def PartitionId.matchesRow (pid : PartitionId) (r : Row) : Bool :=
  pid.keyValues.all fun kv => Row.atCol r kv.1 == kv.2

/-- Partition-level statistical profile combining partition identity, row count,
per-column distributions, and provenance. -/
structure PartitionDistribution where
  identity : PartitionId
  rowCount : Nat
  columns : Nat → ColumnDistribution
  provenance : StatProvenance := {}

/-- Collect exact partition-level distributions for a partition table `t`. -/
def collectPartitionDistribution (pid : PartitionId) (t : Table)
    (numBuckets : Nat := 8) (mcvLimit : Nat := 10)
    (epoch : Nat := 0) : PartitionDistribution :=
  { identity := pid
    rowCount := t.length
    columns := fun col => collectColumnDistribution t col numBuckets mcvLimit epoch
    provenance := { method := .exact, epoch := epoch, stale := false } }

/-- Check internal consistency of a partition's distribution at column `col`. -/
def PartitionDistribution.consistentAt (pd : PartitionDistribution) (col : Nat) : Bool :=
  (pd.columns col).consistent

theorem collectPartitionDistribution_consistent (pid : PartitionId) (t : Table)
    (col numBuckets mcvLimit epoch : Nat) :
    (collectPartitionDistribution pid t numBuckets mcvLimit epoch).consistentAt col = true :=
  collectColumnDistribution_consistent t col numBuckets mcvLimit epoch

/-- Identity-aware equality filter interval on a partition:
if `pid.keyValues` binds `col` to a value `kv ≠ v`, the partition is pruned to `[0, 0]`;
if `kv = v` and `v ≠ .null`, every row matches so the interval is `[rowCount, rowCount]`;
otherwise falls back to the column distribution interval. -/
def PartitionDistribution.filterEqIntervalWithIdentity (pd : PartitionDistribution)
    (col : Nat) (v : Cell) : CardInterval :=
  if v = .null then
    CardInterval.exact 0
  else
    match pd.identity.keyValues.lookup col with
    | some kv =>
      if kv = v then CardInterval.exact pd.rowCount
      else CardInterval.exact 0
    | none => (pd.columns col).filterEqInterval v

theorem PartitionDistribution.filterEqIntervalWithIdentity_sound
    (pid : PartitionId) (t : Table) (col numBuckets mcvLimit epoch : Nat) (v : Cell)
    (hmatch : ∀ r ∈ t, pid.matchesRow r = true) :
    let pd := collectPartitionDistribution pid t numBuckets mcvLimit epoch
    (pd.filterEqIntervalWithIdentity col v).WF ∧
    (pd.filterEqIntervalWithIdentity col v).Contains
      (t.filter (test (.eq (.col col) (.lit v)))).length := by
  dsimp only [PartitionDistribution.filterEqIntervalWithIdentity, collectPartitionDistribution]
  by_cases hv : v = .null
  · subst hv
    simp only [↓reduceIte]
    have hzero : (t.filter (test (.eq (.col col) (.lit .null)))).length = 0 := by
      rw [filter_eq_length, collectFreqs_lookup]
      simp
    rw [hzero]
    exact ⟨CardInterval.exact_wf 0, CardInterval.exact_contains 0⟩
  · simp only [hv, ↓reduceIte]
    cases hlu : pid.keyValues.lookup col with
    | none =>
      exact collectColumnDistribution_filterEq_sound t col numBuckets mcvLimit epoch v
    | some kv =>
      have hmem : (col, kv) ∈ pid.keyValues := lookup_mem hlu
      have hall : ∀ r ∈ t, Row.atCol r col = kv := by
        intro r hr
        have hm := hmatch r hr
        unfold PartitionId.matchesRow at hm
        rw [List.all_eq_true] at hm
        exact eq_of_beq (hm (col, kv) hmem)
      by_cases hkv : kv = v
      · subst hkv
        simp only [↓reduceIte]
        have hfilt : t.filter (test (.eq (.col col) (.lit kv))) = t := by
          rw [List.filter_eq_self]
          intro r hr
          rw [test_eq_col_lit]
          simp [hall r hr, hv]
        rw [hfilt]
        exact ⟨CardInterval.exact_wf _, CardInterval.exact_contains _⟩
      · simp only [hkv, ↓reduceIte]
        have hfilt : t.filter (test (.eq (.col col) (.lit v))) = [] := by
          rw [List.filter_eq_nil_iff]
          intro r hr
          rw [test_eq_col_lit]
          simp [hall r hr, hkv]
        rw [hfilt, List.length_nil]
        exact ⟨CardInterval.exact_wf 0, CardInterval.exact_contains 0⟩

/-- Total rows across a list of partitions. -/
def totalPartitionRows (ps : List PartitionDistribution) : Nat :=
  (ps.map (·.rowCount)).sum

/-- Aggregate per-partition certified cardinality intervals by interval addition. -/
def aggregatePartitionIntervals (ps : List PartitionDistribution)
    (iv : PartitionDistribution → CardInterval) : CardInterval :=
  ps.foldl (fun acc p => CardInterval.add acc (iv p)) (CardInterval.exact 0)

theorem aggregatePartitionIntervals_wf (ps : List PartitionDistribution)
    (iv : PartitionDistribution → CardInterval)
    (h : ∀ p ∈ ps, (iv p).WF) :
    (aggregatePartitionIntervals ps iv).WF :=
  foldl_cardInterval_add_wf ps iv (CardInterval.exact 0) (CardInterval.exact_wf 0) h

theorem aggregatePartitionIntervals_sound (parts : List (PartitionId × Table))
    (numBuckets mcvLimit epoch : Nat) (pred : Pred)
    (iv : PartitionDistribution → CardInterval)
    (hsound : ∀ pt ∈ parts,
      let pd := collectPartitionDistribution pt.1 pt.2 numBuckets mcvLimit epoch
      (iv pd).WF ∧ (iv pd).Contains (pt.2.filter (test pred)).length) :
    let ps := parts.map fun pt => collectPartitionDistribution pt.1 pt.2 numBuckets mcvLimit epoch
    (aggregatePartitionIntervals ps iv).WF ∧
    (aggregatePartitionIntervals ps iv).Contains
      ((parts.flatMap Prod.snd).filter (test pred)).length := by
  dsimp only
  have hwf : (aggregatePartitionIntervals
      (parts.map fun pt => collectPartitionDistribution pt.1 pt.2 numBuckets mcvLimit epoch) iv).WF := by
    apply aggregatePartitionIntervals_wf
    intro p hp
    rcases List.mem_map.mp hp with ⟨pt, hpt, rfl⟩
    exact (hsound pt hpt).1
  refine ⟨hwf, ?_⟩
  rw [filter_flatMap_length]
  unfold aggregatePartitionIntervals
  rw [List.foldl_map]
  have hcont := foldl_cardInterval_add_contains parts
    (fun pt => iv (collectPartitionDistribution pt.1 pt.2 numBuckets mcvLimit epoch))
    (fun pt => (pt.2.filter (test pred)).length)
    (CardInterval.exact 0) 0 (CardInterval.exact_contains 0)
    (fun pt hpt => (hsound pt hpt).2)
  simpa using hcont

/-- Partition-level NDV lower and upper bounds across a list of partitions:
`lower = max_i ndv_i`, `upper = min (∑ nonNull_i) (∑ ndv_i)`. -/
def partitionNDVBounds (ps : List PartitionDistribution) (col : Nat) : Nat × Nat :=
  let lo := (ps.map fun p => (p.columns col).ndv).foldl max 0
  let sumNdv := (ps.map fun p => (p.columns col).ndv).sum
  let sumNonNull := (ps.map fun p => (p.columns col).nonNullCount).sum
  (lo, min sumNonNull sumNdv)

/-- Global non-NULL NDV across concatenated tables is at least each partition's NDV. -/
theorem partition_ndv_lower_bound (ts : List Table) (col : Nat) :
    ∀ t ∈ ts, nonNullNDV t col ≤ nonNullNDV ts.flatten col := by
  intro t ht
  apply nonNullNDV_le_of_subtable
  intro r hr
  exact List.mem_flatten.mpr ⟨t, ht, hr⟩

/-- Global non-NULL NDV across concatenated tables never exceeds the sum of partition NDVs. -/
theorem partition_ndv_upper_bound (ts : List Table) (col : Nat) :
    nonNullNDV ts.flatten col ≤ (ts.map fun t => nonNullNDV t col).sum := by
  induction ts with
  | nil => simp [nonNullNDV_empty]
  | cons t rest ih =>
    simp only [List.flatten_cons, List.map_cons, List.sum_cons]
    exact le_trans (nonNullNDV_append_le t rest.flatten col) (Nat.add_le_add_left ih _)

/-- Soundness of `partitionNDVBounds` against the concatenated table. -/
theorem partitionNDVBounds_sound (parts : List (PartitionId × Table))
    (col numBuckets mcvLimit epoch : Nat) :
    let ps := parts.map fun pt => collectPartitionDistribution pt.1 pt.2 numBuckets mcvLimit epoch
    let (lo, hi) := partitionNDVBounds ps col
    let globalNdv := nonNullNDV (parts.flatMap Prod.snd) col
    lo ≤ globalNdv ∧ globalNdv ≤ hi := by
  dsimp only [partitionNDVBounds]
  have hflat : parts.flatMap Prod.snd = (parts.map Prod.snd).flatten :=
    flatMap_eq_flatten_map Prod.snd parts
  rw [hflat]
  constructor
  · apply foldl_max_le_of_all_le _ 0 _ (Nat.zero_le _)
    intro x hx
    rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
    rcases List.mem_map.mp hp with ⟨pt, hpt, rfl⟩
    exact partition_ndv_lower_bound (parts.map Prod.snd) col pt.2
      (List.mem_map.mpr ⟨pt, hpt, rfl⟩)
  · apply Nat.le_min.mpr
    constructor
    · have hle := nonNullNDV_le_nonNullCount (parts.map Prod.snd).flatten col
      have hsum : nonNullCount (parts.map Prod.snd).flatten col =
          ((parts.map fun pt => collectPartitionDistribution pt.1 pt.2 numBuckets mcvLimit epoch).map
            fun p => (p.columns col).nonNullCount).sum := by
        unfold nonNullCount
        rw [nonNullCells_flatten, List.length_flatten, List.map_map, List.map_map, List.map_map]
        rfl
      rw [← hsum]
      exact hle
    · have hup := partition_ndv_upper_bound (parts.map Prod.snd) col
      simpa [List.map_map, collectPartitionDistribution, collectColumnDistribution] using hup

/-!
## #2 Fragment-Level Distributions
-/

/-- Fragment-level statistical summary derived from a storage `FragmentData`, combining
per-column distributions, zone maps, row count, byte size, and provenance. -/
structure FragmentDistribution where
  fragmentId : Nat
  rowCount : Nat
  byteSize : Nat
  zones : List (Nat × ZoneSummary)
  columns : Nat → ColumnDistribution
  provenance : StatProvenance := {}

/-- Collect exact fragment-level statistics from a storage `FragmentData`. -/
def collectFragmentDistribution (fid : Nat) (seg : FragmentData)
    (numBuckets : Nat := 8) (mcvLimit : Nat := 10)
    (epoch : Nat := 0) : FragmentDistribution :=
  { fragmentId := fid
    rowCount := seg.rows.length
    byteSize := seg.byteSize
    zones := seg.zones
    columns := fun col => collectColumnDistribution seg.rows col numBuckets mcvLimit epoch
    provenance := { method := .exact, epoch := epoch, stale := false } }

/-- Look up the recorded `ZoneSummary` for column `col` in a fragment distribution. -/
def FragmentDistribution.zone? (fd : FragmentDistribution) (col : Nat) : Option ZoneSummary :=
  fd.zones.lookup col

/-- Zone-map-assisted check for whether a fragment may contain non-NULL cell `v` in `col`. -/
def FragmentDistribution.mayContainEq (fd : FragmentDistribution) (col : Nat) (v : Cell) : Bool :=
  if v == .null then
    false
  else
    match fd.zone? col with
    | none => true
    | some zm =>
      match zm.bounds with
      | none => false
      | some (lo, hi) => statCellLe lo v && statCellLe v hi

/-- Zone-map-pruned equality filter interval for a fragment. -/
def FragmentDistribution.prunedFilterEqInterval (fd : FragmentDistribution)
    (col : Nat) (v : Cell) : CardInterval :=
  if fd.mayContainEq col v then
    (fd.columns col).filterEqInterval v
  else
    CardInterval.exact 0

/-- Total rows across a list of fragments. -/
def fragmentsTotalRows (frags : List FragmentDistribution) : Nat :=
  (frags.map (·.rowCount)).sum

/-- Total encoded bytes across a list of fragments. -/
def fragmentsTotalBytes (frags : List FragmentDistribution) : Nat :=
  (frags.map (·.byteSize)).sum

/-- Aggregate per-fragment cardinality intervals by interval addition. -/
def aggregateFragmentIntervals (frags : List FragmentDistribution)
    (iv : FragmentDistribution → CardInterval) : CardInterval :=
  frags.foldl (fun acc f => CardInterval.add acc (iv f)) (CardInterval.exact 0)

theorem collectFragmentDistribution_consistent (fid : Nat) (seg : FragmentData)
    (col numBuckets mcvLimit epoch : Nat) :
    ((collectFragmentDistribution fid seg numBuckets mcvLimit epoch).columns col).consistent = true :=
  collectColumnDistribution_consistent seg.rows col numBuckets mcvLimit epoch

theorem fragmentsTotalRows_eq_concatFragments (segs : List FragmentData)
    (numBuckets mcvLimit epoch : Nat) :
    fragmentsTotalRows (segs.map fun s => collectFragmentDistribution 0 s numBuckets mcvLimit epoch) =
      (concatFragments segs).length := by
  unfold fragmentsTotalRows concatFragments
  induction segs with
  | nil => simp
  | cons s rest ih =>
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append]
    rw [ih]
    rfl

theorem FragmentDistribution.mayContainEq_sound (fid : Nat) (seg : FragmentData)
    (col numBuckets mcvLimit epoch : Nat) (v : Cell)
    (hvalid : seg.Valid)
    (hprune : (collectFragmentDistribution fid seg numBuckets mcvLimit epoch).mayContainEq col v = false) :
    (seg.rows.filter (test (.eq (.col col) (.lit v)))).length = 0 := by
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro r hr
  rw [test_eq_col_lit]
  by_cases hv : v = .null
  · subst hv; simp
  · unfold mayContainEq collectFragmentDistribution zone? at hprune
    simp only [beq_iff_eq, hv, ↓reduceIte] at hprune
    cases hzm : seg.zones.lookup col with
    | none => simp [hzm] at hprune
    | some zm =>
      simp only [hzm] at hprune
      have hzm_valid : zm.Valid col seg.rows := seg.zone?_valid hvalid hzm
      have hrow := hzm_valid r hr
      dsimp only at hrow
      by_cases hnull : Row.atCol r col = .null
      · simp [hnull]
      · simp only [hnull, ↓reduceIte] at hrow
        rcases hrow with ⟨⟨lo, hi⟩, hb, hlo, hhi⟩
        rw [hb] at hprune
        simp only [Bool.and_eq_false_iff] at hprune
        intro htrue
        simp only [decide_eq_true_eq] at htrue
        rcases htrue with ⟨_, heq⟩
        subst heq
        rcases hprune with h1 | h2
        · rw [hlo] at h1; cases h1
        · rw [hhi] at h2; cases h2

theorem FragmentDistribution.prunedFilterEqInterval_sound (fid : Nat) (seg : FragmentData)
    (col numBuckets mcvLimit epoch : Nat) (v : Cell) (hvalid : seg.Valid) :
    let fd := collectFragmentDistribution fid seg numBuckets mcvLimit epoch
    (fd.prunedFilterEqInterval col v).WF ∧
    (fd.prunedFilterEqInterval col v).Contains
      (seg.rows.filter (test (.eq (.col col) (.lit v)))).length := by
  dsimp only [prunedFilterEqInterval]
  cases hmay : (collectFragmentDistribution fid seg numBuckets mcvLimit epoch).mayContainEq col v with
  | true =>
    simp only [↓reduceIte]
    exact collectColumnDistribution_filterEq_sound seg.rows col numBuckets mcvLimit epoch v
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hzero := FragmentDistribution.mayContainEq_sound fid seg col numBuckets mcvLimit epoch v
      hvalid hmay
    rw [hzero]
    exact ⟨CardInterval.exact_wf 0, CardInterval.exact_contains 0⟩

theorem aggregateFragmentIntervals_eq_sound (segs : List FragmentData)
    (col numBuckets mcvLimit epoch : Nat) (v : Cell)
    (hvalid : ∀ s ∈ segs, s.Valid) :
    let frags := segs.map fun s => collectFragmentDistribution 0 s numBuckets mcvLimit epoch
    let iv := aggregateFragmentIntervals frags fun f => f.prunedFilterEqInterval col v
    iv.WF ∧ iv.Contains ((concatFragments segs).filter (test (.eq (.col col) (.lit v)))).length := by
  dsimp only [aggregateFragmentIntervals, concatFragments]
  rw [List.foldl_map, filter_flatMap_length]
  have hwf := foldl_cardInterval_add_wf segs
    (fun s => (collectFragmentDistribution 0 s numBuckets mcvLimit epoch).prunedFilterEqInterval col v)
    (CardInterval.exact 0) (CardInterval.exact_wf 0)
    (fun s hs => (FragmentDistribution.prunedFilterEqInterval_sound 0 s col numBuckets mcvLimit epoch v
      (hvalid s hs)).1)
  have hcont := foldl_cardInterval_add_contains segs
    (fun s => (collectFragmentDistribution 0 s numBuckets mcvLimit epoch).prunedFilterEqInterval col v)
    (fun s => (s.rows.filter (test (.eq (.col col) (.lit v)))).length)
    (CardInterval.exact 0) 0 (CardInterval.exact_contains 0)
    (fun s hs => (FragmentDistribution.prunedFilterEqInterval_sound 0 s col numBuckets mcvLimit epoch v
      (hvalid s hs)).2)
  exact ⟨hwf, by simpa using hcont⟩

/-!
## #3 Conditional Distributions within Fragments
-/

/-- Distribution of column `col` within a fragment conditioned on predicate `condition`. -/
structure ConditionalFragmentDistribution where
  fragmentId : Nat
  condition : Pred
  baseRowCount : Nat
  condRowCount : Nat
  col : Nat
  distribution : ColumnDistribution
  selectivityBp : Nat
  deriving Repr, DecidableEq

/-- Collect the exact conditional distribution of `col` within `seg` given `condition`. -/
def collectConditionalFragmentDistribution (fid : Nat) (seg : FragmentData)
    (condition : Pred) (col : Nat)
    (numBuckets : Nat := 8) (mcvLimit : Nat := 10)
    (epoch : Nat := 0) : ConditionalFragmentDistribution :=
  let filtered := seg.rows.filter (test condition)
  let selBp :=
    if seg.rows.length = 0 then 0
    else (filtered.length * 10000) / seg.rows.length
  { fragmentId := fid
    condition := condition
    baseRowCount := seg.rows.length
    condRowCount := filtered.length
    col := col
    distribution := collectColumnDistribution filtered col numBuckets mcvLimit epoch
    selectivityBp := selBp }

/-- Certified interval for `condition ∧ (col = v)` from a conditional fragment distribution. -/
def ConditionalFragmentDistribution.filterEqGivenCond (cd : ConditionalFragmentDistribution)
    (v : Cell) : CardInterval :=
  cd.distribution.filterEqInterval v

/-- Certified interval for `condition ∧ (col > c)` from a conditional fragment distribution. -/
def ConditionalFragmentDistribution.filterGtGivenCond (cd : ConditionalFragmentDistribution)
    (c : ℚ) : CardInterval :=
  cd.distribution.filterGtInterval c

/-- Certified interval for `condition ∧ (col < c)` from a conditional fragment distribution. -/
def ConditionalFragmentDistribution.filterLtGivenCond (cd : ConditionalFragmentDistribution)
    (c : ℚ) : CardInterval :=
  cd.distribution.filterLtInterval c

private theorem filter_test_and (t : Table) (p q : Pred) :
    t.filter (test (.and p q)) = (t.filter (test p)).filter (test q) := by
  induction t with
  | nil => simp
  | cons r rest ih =>
    rw [List.filter_cons, test_and, List.filter_cons]
    cases hp : test p r <;> cases hq : test q r
    · simp [ih]
    · simp [ih]
    · simp [hq, ih]
    · simp [hq, ih]

theorem collectConditionalFragmentDistribution_consistent (fid : Nat) (seg : FragmentData)
    (cond : Pred) (col numBuckets mcvLimit epoch : Nat) :
    (collectConditionalFragmentDistribution fid seg cond col numBuckets mcvLimit epoch).distribution.consistent = true :=
  collectColumnDistribution_consistent _ col numBuckets mcvLimit epoch

theorem collectConditionalFragmentDistribution_rowCount_le (fid : Nat) (seg : FragmentData)
    (cond : Pred) (col numBuckets mcvLimit epoch : Nat) :
    let cd := collectConditionalFragmentDistribution fid seg cond col numBuckets mcvLimit epoch
    cd.condRowCount ≤ cd.baseRowCount :=
  filter_length_le_length (test cond) seg.rows

theorem collectConditionalFragmentDistribution_selectivityBp_le (fid : Nat) (seg : FragmentData)
    (cond : Pred) (col numBuckets mcvLimit epoch : Nat) :
    (collectConditionalFragmentDistribution fid seg cond col numBuckets mcvLimit epoch).selectivityBp ≤ 10000 := by
  unfold collectConditionalFragmentDistribution
  dsimp only
  by_cases h0 : seg.rows.length = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    exact div_mul_le_of_le (filter_length_le_length (test cond) seg.rows)

theorem collectConditionalFragmentDistribution_ndv_le (fid : Nat) (seg : FragmentData)
    (cond : Pred) (col numBuckets mcvLimit epoch : Nat) :
    (collectConditionalFragmentDistribution fid seg cond col numBuckets mcvLimit epoch).distribution.ndv ≤
      nonNullNDV seg.rows col := by
  dsimp only [collectConditionalFragmentDistribution, collectColumnDistribution]
  apply nonNullNDV_le_of_subtable
  intro r hr
  exact (List.mem_filter.mp hr).1

theorem collectConditionalFragmentDistribution_filterEq_sound (fid : Nat) (seg : FragmentData)
    (cond : Pred) (col numBuckets mcvLimit epoch : Nat) (v : Cell) :
    let cd := collectConditionalFragmentDistribution fid seg cond col numBuckets mcvLimit epoch
    (cd.filterEqGivenCond v).WF ∧
    (cd.filterEqGivenCond v).Contains
      (seg.rows.filter (test (.and cond (.eq (.col col) (.lit v))))).length := by
  rw [filter_test_and]
  exact collectColumnDistribution_filterEq_sound
    (seg.rows.filter (test cond)) col numBuckets mcvLimit epoch v

theorem collectConditionalFragmentDistribution_filterGt_sound (fid : Nat) (seg : FragmentData)
    (cond : Pred) (col numBuckets mcvLimit epoch : Nat) (hk : 0 < numBuckets) (c : ℚ) :
    let cd := collectConditionalFragmentDistribution fid seg cond col numBuckets mcvLimit epoch
    (cd.filterGtGivenCond c).WF ∧
    (cd.filterGtGivenCond c).Contains
      (seg.rows.filter (test (.and cond (.gt (.col col) (.lit (.num c)))))).length := by
  rw [filter_test_and]
  exact collectColumnDistribution_filterGt_sound
    (seg.rows.filter (test cond)) col numBuckets mcvLimit epoch hk c

theorem collectConditionalFragmentDistribution_filterLt_sound (fid : Nat) (seg : FragmentData)
    (cond : Pred) (col numBuckets mcvLimit epoch : Nat) (hk : 0 < numBuckets) (c : ℚ) :
    let cd := collectConditionalFragmentDistribution fid seg cond col numBuckets mcvLimit epoch
    (cd.filterLtGivenCond c).WF ∧
    (cd.filterLtGivenCond c).Contains
      (seg.rows.filter (test (.and cond (.gt (.lit (.num c)) (.col col))))).length := by
  rw [filter_test_and]
  exact collectColumnDistribution_filterLt_sound
    (seg.rows.filter (test cond)) col numBuckets mcvLimit epoch hk c

/-!
## #4 Fragment Overlap and Disjointness Estimation
-/

/-- Two column zone maps are certified range-disjoint when either has no non-NULL bounds
or their `[lo, hi]` intervals are strictly separated under `statCellLt`. -/
def zoneRangeDisjoint (z1 z2 : ZoneSummary) : Bool :=
  match z1.bounds, z2.bounds with
  | none, _ => true
  | _, none => true
  | some (lo1, hi1), some (lo2, hi2) => statCellLt hi1 lo2 || statCellLt hi2 lo1

theorem zoneRangeDisjoint_symm (z1 z2 : ZoneSummary) :
    zoneRangeDisjoint z1 z2 = zoneRangeDisjoint z2 z1 := by
  unfold zoneRangeDisjoint
  cases z1.bounds with
  | none =>
    cases z2.bounds <;> rfl
  | some b1 =>
    cases z2.bounds with
    | none => rfl
    | some b2 =>
      rcases b1 with ⟨lo1, hi1⟩
      rcases b2 with ⟨lo2, hi2⟩
      simp [Bool.or_comm]

private theorem statCellLt_not_both_le_aux {x y v : Cell}
    (hlt : statCellLt x y = true) (hvx : statCellLe v x = true) (hyv : statCellLe y v = true) : False := by
  have hle_yx : statCellLe y x = true := statCellLe_trans hyv hvx
  unfold statCellLt at hlt
  have hcmp : x.compare? y = some .lt := eq_of_beq hlt
  have hswap := statCell_compare?_swap x y
  rw [hcmp] at hswap
  unfold statCellLe at hle_yx
  rw [hswap] at hle_yx
  cases hle_yx

/-- Certified disjointness: range-disjoint valid zone maps share no common non-NULL cell. -/
theorem zoneRangeDisjoint_no_common_nonNull {z1 z2 : ZoneSummary}
    {rows1 rows2 : Table} {col : Nat}
    (hv1 : z1.Valid col rows1) (hv2 : z2.Valid col rows2)
    (hdisj : zoneRangeDisjoint z1 z2 = true) :
    ∀ v ∈ nonNullCells rows1 col, v ∉ nonNullCells rows2 col := by
  intro v hv1_mem hv2_mem
  unfold nonNullCells columnCells at hv1_mem hv2_mem
  rcases List.mem_filter.mp hv1_mem with ⟨hm1, hne1⟩
  rcases List.mem_map.mp hm1 with ⟨r1, hr1, rfl⟩
  rcases List.mem_filter.mp hv2_mem with ⟨hm2, _⟩
  rcases List.mem_map.mp hm2 with ⟨r2, hr2, heq⟩
  have hne : Row.atCol r1 col ≠ .null := by simpa using hne1
  have hne2 : Row.atCol r2 col ≠ .null := by rw [heq]; exact hne
  have h1 := hv1 r1 hr1
  have h2 := hv2 r2 hr2
  dsimp only at h1 h2
  simp only [hne, ↓reduceIte] at h1
  simp only [hne2, ↓reduceIte] at h2
  rcases h1 with ⟨⟨lo1, hi1⟩, hb1, hlo1, hhi1⟩
  rcases h2 with ⟨⟨lo2, hi2⟩, hb2, hlo2, hhi2⟩
  unfold zoneRangeDisjoint at hdisj
  rw [hb1, hb2] at hdisj
  simp only [Bool.or_eq_true] at hdisj
  rw [heq] at hlo2 hhi2
  rcases hdisj with hlt1 | hlt2
  · exact statCellLt_not_both_le_aux hlt1 hhi1 hlo2
  · exact statCellLt_not_both_le_aux hlt2 hhi2 hlo1

/-- Equi-join inner product between range-disjoint valid fragments is identically zero. -/
theorem zoneRangeDisjoint_freqInnerProduct_zero {z1 z2 : ZoneSummary}
    {rows1 rows2 : Table} {col : Nat}
    (hv1 : z1.Valid col rows1) (hv2 : z2.Valid col rows2)
    (hdisj : zoneRangeDisjoint z1 z2 = true) :
    freqInnerProduct (collectFreqs rows1 col) (collectFreqs rows2 col) = 0 := by
  have hno := zoneRangeDisjoint_no_common_nonNull hv1 hv2 hdisj
  have hkeys : ∀ p ∈ collectFreqs rows1 col, freqLookup (collectFreqs rows2 col) p.1 = 0 := by
    intro p hp
    have hp_mem : p.1 ∈ nonNullCells rows1 col := by
      have hm : p.1 ∈ (collectFreqs rows1 col).map Prod.fst := List.mem_map.mpr ⟨p, hp, rfl⟩
      rwa [collectFreqs, mem_keys_buildFreqTable] at hm
    have hp_not2 : p.1 ∉ nonNullCells rows2 col := hno p.1 hp_mem
    unfold collectFreqs
    rw [freqLookup_buildFreqTable]
    exact List.count_eq_zero.mpr hp_not2
  unfold freqInnerProduct
  have hzero_map : ∀ fs : List (Cell × Nat),
      (∀ p ∈ fs, freqLookup (collectFreqs rows2 col) p.1 = 0) →
      (fs.map fun p => p.2 * freqLookup (collectFreqs rows2 col) p.1).sum = 0 := by
    intro fs hfs
    induction fs with
    | nil => simp
    | cons p rest ih =>
      simp only [List.map_cons, List.sum_cons, hfs p (List.mem_cons_self ..), Nat.mul_zero,
        Nat.zero_add]
      exact ih (fun q hq => hfs q (List.mem_cons_of_mem _ hq))
  exact hzero_map (collectFreqs rows1 col) hkeys

private theorem dedup_append_length_of_disjoint {α : Type} [DecidableEq α] {xs ys : List α}
    (hdisj : ∀ x ∈ xs, x ∉ ys) :
    (xs ++ ys).dedup.length = xs.dedup.length + ys.dedup.length := by
  apply le_antisymm (dedup_append_length_le xs ys)
  have hnd : (xs.dedup ++ ys.dedup).Nodup := by
    rw [List.nodup_append]
    refine ⟨List.nodup_dedup xs, List.nodup_dedup ys, ?_⟩
    intro a ha hb
    rw [List.mem_dedup] at ha hb
    exact hdisj a ha hb
  rw [← List.length_append]
  apply nodup_subset_len_le hnd
  intro x hx
  rw [List.mem_dedup, List.mem_append]
  rw [List.mem_append, List.mem_dedup, List.mem_dedup] at hx
  exact hx

/-- Exact NDV additivity when two fragments have certified range-disjoint zone maps. -/
theorem zoneRangeDisjoint_ndv_additive {z1 z2 : ZoneSummary}
    {rows1 rows2 : Table} {col : Nat}
    (hv1 : z1.Valid col rows1) (hv2 : z2.Valid col rows2)
    (hdisj : zoneRangeDisjoint z1 z2 = true) :
    nonNullNDV (rows1 ++ rows2) col = nonNullNDV rows1 col + nonNullNDV rows2 col := by
  rw [nonNullNDV_eq_dedup, nonNullNDV_eq_dedup, nonNullNDV_eq_dedup, nonNullCells_append]
  exact dedup_append_length_of_disjoint (zoneRangeDisjoint_no_common_nonNull hv1 hv2 hdisj)

/-- Fragment-level pairwise disjointness check using recorded zone maps (or numeric extrema
fallback when zone maps are absent). -/
def FragmentDistribution.isDisjointFrom (f1 f2 : FragmentDistribution) (col : Nat) : Bool :=
  match f1.zone? col, f2.zone? col with
  | some z1, some z2 => zoneRangeDisjoint z1 z2
  | _, _ =>
    match (f1.columns col).lowerNum, (f1.columns col).upperNum,
          (f2.columns col).lowerNum, (f2.columns col).upperNum with
    | some lo1, some hi1, some lo2, some hi2 => decide (hi1 < lo2 ∨ hi2 < lo1)
    | _, _, _, _ => false

/-- Numeric range overlap width `max(0, min(hi1, hi2) - max(lo1, lo2))` for two intervals. -/
def numericOverlapWidth (lo1 hi1 lo2 hi2 : ℚ) : ℚ :=
  max 0 (min hi1 hi2 - max lo1 lo2)

theorem numericOverlapWidth_nonneg (lo1 hi1 lo2 hi2 : ℚ) :
    0 ≤ numericOverlapWidth lo1 hi1 lo2 hi2 :=
  le_max_left _ _

theorem numericOverlapWidth_zero_of_disjoint {lo1 hi1 lo2 hi2 : ℚ}
    (h : hi1 < lo2 ∨ hi2 < lo1) :
    numericOverlapWidth lo1 hi1 lo2 hi2 = 0 := by
  unfold numericOverlapWidth
  apply max_eq_left
  apply sub_nonpos.mpr
  rcases h with h1 | h2
  · exact le_of_lt (lt_of_le_of_lt (min_le_left _ _) (lt_of_lt_of_le h1 (le_max_right _ _)))
  · exact le_of_lt (lt_of_le_of_lt (min_le_right _ _) (lt_of_lt_of_le h2 (le_max_left _ _)))

/-- Pairwise fragment overlap and disjointness summary for a column. -/
structure FragmentOverlapSummary where
  totalPairs : Nat
  disjointPairs : Nat
  overlappingPairs : Nat
  overlapFactorBp : Nat
  pairwiseDisjoint : Bool
  deriving Repr, DecidableEq

private def countPairsAux {α : Type} (disj : α → α → Bool) : List α → Nat × Nat
  | [] => (0, 0)
  | x :: rest =>
    let dHere := (rest.filter (disj x)).length
    let oHere := rest.length - dHere
    let (dRest, oRest) := countPairsAux disj rest
    (dHere + dRest, oHere + oRest)

/-- Estimate pairwise overlap and disjointness across a list of fragments on `col`. -/
def estimateFragmentOverlap (frags : List FragmentDistribution) (col : Nat) :
    FragmentOverlapSummary :=
  let (disj, ovl) := countPairsAux (fun a b => a.isDisjointFrom b col) frags
  let tot := disj + ovl
  let ovlBp := if tot = 0 then 0 else (ovl * 10000) / tot
  { totalPairs := tot
    disjointPairs := disj
    overlappingPairs := ovl
    overlapFactorBp := ovlBp
    pairwiseDisjoint := ovl == 0 }

theorem estimateFragmentOverlap_counts (frags : List FragmentDistribution) (col : Nat) :
    let s := estimateFragmentOverlap frags col
    s.disjointPairs + s.overlappingPairs = s.totalPairs ∧ s.overlapFactorBp ≤ 10000 := by
  unfold estimateFragmentOverlap
  dsimp only
  refine ⟨rfl, ?_⟩
  set p := countPairsAux (fun a b => a.isDisjointFrom b col) frags
  by_cases h0 : p.1 + p.2 = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    exact div_mul_le_of_le (Nat.le_add_left p.2 p.1)

/-- Certified merged-NDV interval across fragments, interpolating the point estimate between
`max_i ndv_i` and `min (∑ nonNull_i) (∑ ndv_i)` according to `overlapFactorBp`. -/
def estimateMergedNDV (frags : List FragmentDistribution) (col : Nat) : CardInterval :=
  let lo := (frags.map fun f => (f.columns col).ndv).foldl max 0
  let sumNdv := (frags.map fun f => (f.columns col).ndv).sum
  let sumNonNull := (frags.map fun f => (f.columns col).nonNullCount).sum
  let hi := min sumNonNull sumNdv
  let ovl := estimateFragmentOverlap frags col
  let est := lo + ((hi - lo) * (10000 - ovl.overlapFactorBp)) / 10000
  CardInterval.ofBounds lo est hi

theorem estimateMergedNDV_wf (frags : List FragmentDistribution) (col : Nat) :
    (estimateMergedNDV frags col).WF :=
  CardInterval.ofBounds_wf _ _ _

theorem estimateMergedNDV_sound (segs : List FragmentData)
    (col numBuckets mcvLimit epoch : Nat) :
    let frags := segs.map fun s => collectFragmentDistribution 0 s numBuckets mcvLimit epoch
    let iv := estimateMergedNDV frags col
    iv.WF ∧ iv.Contains (nonNullNDV (concatFragments segs) col) := by
  dsimp only [estimateMergedNDV, concatFragments]
  have hflat : segs.flatMap FragmentData.rows = (segs.map FragmentData.rows).flatten :=
    flatMap_eq_flatten_map FragmentData.rows segs
  rw [hflat]
  refine ⟨CardInterval.ofBounds_wf _ _ _, CardInterval.ofBounds_contains ?_ ?_⟩
  · apply foldl_max_le_of_all_le _ 0 _ (Nat.zero_le _)
    intro x hx
    rcases List.mem_map.mp hx with ⟨f, hf, rfl⟩
    rcases List.mem_map.mp hf with ⟨s, hs, rfl⟩
    exact partition_ndv_lower_bound (segs.map FragmentData.rows) col s.rows
      (List.mem_map.mpr ⟨s, hs, rfl⟩)
  · apply Nat.le_min.mpr
    constructor
    · have hle := nonNullNDV_le_nonNullCount (segs.map FragmentData.rows).flatten col
      have hsum : nonNullCount (segs.map FragmentData.rows).flatten col =
          ((segs.map fun s => collectFragmentDistribution 0 s numBuckets mcvLimit epoch).map
            fun f => (f.columns col).nonNullCount).sum := by
        unfold nonNullCount
        rw [nonNullCells_flatten, List.length_flatten, List.map_map, List.map_map, List.map_map]
        rfl
      rw [← hsum]
      exact hle
    · have hup := partition_ndv_upper_bound (segs.map FragmentData.rows) col
      simpa [List.map_map, collectFragmentDistribution, collectColumnDistribution] using hup

/-!
## #5 Fragment Population and Occupancy / Density
-/

/-- Occupancy and density metrics for a single storage fragment. -/
structure FragmentOccupancy where
  fragmentId : Nat
  liveRows : Nat
  deletedRows : Nat := 0
  rowCapacity : Nat
  usedBytes : Nat
  byteCapacity : Nat
  deriving Repr, DecidableEq

/-- Build a `FragmentOccupancy` record from a `FragmentData` and target row/byte capacities. -/
def FragmentOccupancy.ofFragmentData (fid : Nat) (seg : FragmentData)
    (rowCapacity byteCapacity : Nat) (deletedRows : Nat := 0) : FragmentOccupancy :=
  { fragmentId := fid
    liveRows := seg.rows.length
    deletedRows := deletedRows
    rowCapacity := rowCapacity
    usedBytes := seg.byteSize
    byteCapacity := byteCapacity }

/-- Total physical slots (live + deleted tombstones) occupied in the fragment. -/
def FragmentOccupancy.totalSlots (o : FragmentOccupancy) : Nat :=
  o.liveRows + o.deletedRows

/-- Row occupancy in basis points (`0..10000`) relative to `rowCapacity`. -/
def FragmentOccupancy.rowOccupancyBp (o : FragmentOccupancy) : Nat :=
  if o.rowCapacity = 0 then 0 else min 10000 ((o.liveRows * 10000) / o.rowCapacity)

/-- Live-row density in basis points (`0..10000`) relative to `liveRows + deletedRows`. -/
def FragmentOccupancy.liveDensityBp (o : FragmentOccupancy) : Nat :=
  if o.totalSlots = 0 then 10000 else (o.liveRows * 10000) / o.totalSlots

/-- Byte occupancy in basis points (`0..10000`) relative to `byteCapacity`. -/
def FragmentOccupancy.byteOccupancyBp (o : FragmentOccupancy) : Nat :=
  if o.byteCapacity = 0 then 0 else min 10000 ((o.usedBytes * 10000) / o.byteCapacity)

/-- Average encoded bytes per live row (0 when empty). -/
def FragmentOccupancy.avgRowBytes (o : FragmentOccupancy) : Nat :=
  if o.liveRows = 0 then 0 else o.usedBytes / o.liveRows

/-- Whether a fragment's row occupancy falls below `thresholdBp`. -/
def FragmentOccupancy.isUnderfilled (o : FragmentOccupancy) (thresholdBp : Nat) : Bool :=
  decide (o.rowOccupancyBp < thresholdBp)

/-- Whether tombstone bloat has lowered live density below `minDensityBp`. -/
def FragmentOccupancy.needsCompaction (o : FragmentOccupancy) (minDensityBp : Nat) : Bool :=
  decide (o.liveDensityBp < minDensityBp)

theorem FragmentOccupancy.rowOccupancyBp_le (o : FragmentOccupancy) :
    o.rowOccupancyBp ≤ 10000 := by
  unfold rowOccupancyBp
  split
  · omega
  · exact Nat.min_le_left _ _

theorem FragmentOccupancy.byteOccupancyBp_le (o : FragmentOccupancy) :
    o.byteOccupancyBp ≤ 10000 := by
  unfold byteOccupancyBp
  split
  · omega
  · exact Nat.min_le_left _ _

theorem FragmentOccupancy.liveDensityBp_le (o : FragmentOccupancy) :
    o.liveDensityBp ≤ 10000 := by
  unfold liveDensityBp totalSlots
  by_cases h0 : o.liveRows + o.deletedRows = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    exact div_mul_le_of_le (Nat.le_add_right o.liveRows o.deletedRows)

theorem FragmentOccupancy.liveDensityBp_no_deletes (o : FragmentOccupancy)
    (hdel : o.deletedRows = 0) : o.liveDensityBp = 10000 := by
  unfold liveDensityBp totalSlots
  rw [hdel, Nat.add_zero]
  by_cases h0 : o.liveRows = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    exact Nat.mul_div_cancel_left 10000 (Nat.pos_of_ne_zero h0)

/-- Population-level summary of fragment counts, occupancy, and density across a table or partition. -/
structure FragmentPopulationSummary where
  fragmentCount : Nat
  nonEmptyFragments : Nat
  emptyFragments : Nat
  totalLiveRows : Nat
  totalDeletedRows : Nat
  totalRowCapacity : Nat
  totalUsedBytes : Nat
  minRows : Nat
  maxRows : Nat
  overallOccupancyBp : Nat
  overallLiveDensityBp : Nat
  deriving Repr, DecidableEq

/-- Summarize fragment population and occupancy/density across `os`. -/
def summarizeFragmentPopulation (os : List FragmentOccupancy) : FragmentPopulationSummary :=
  let nonEmpty := (os.filter fun o => 0 < o.liveRows).length
  let empty := (os.filter fun o => o.liveRows == 0).length
  let live := (os.map (·.liveRows)).sum
  let del := (os.map (·.deletedRows)).sum
  let cap := (os.map (·.rowCapacity)).sum
  let bytes := (os.map (·.usedBytes)).sum
  let minR := match os with
    | [] => 0
    | o :: rest => rest.foldl (fun acc x => min acc x.liveRows) o.liveRows
  let maxR := os.foldl (fun acc x => max acc x.liveRows) 0
  let occBp := if cap = 0 then 0 else min 10000 ((live * 10000) / cap)
  let densBp := if live + del = 0 then 10000 else (live * 10000) / (live + del)
  { fragmentCount := os.length
    nonEmptyFragments := nonEmpty
    emptyFragments := empty
    totalLiveRows := live
    totalDeletedRows := del
    totalRowCapacity := cap
    totalUsedBytes := bytes
    minRows := minR
    maxRows := maxR
    overallOccupancyBp := occBp
    overallLiveDensityBp := densBp }

theorem summarizeFragmentPopulation_counts (os : List FragmentOccupancy) :
    let s := summarizeFragmentPopulation os
    s.nonEmptyFragments + s.emptyFragments = s.fragmentCount := by
  dsimp only [summarizeFragmentPopulation]
  induction os with
  | nil => simp
  | cons o rest ih =>
    simp only [List.filter_cons, List.length_cons]
    by_cases h0 : o.liveRows = 0
    · simp [h0]; omega
    · have hpos : 0 < o.liveRows := Nat.pos_of_ne_zero h0
      simp [h0, hpos]; omega

theorem summarizeFragmentPopulation_bp_bounds (os : List FragmentOccupancy) :
    let s := summarizeFragmentPopulation os
    s.overallOccupancyBp ≤ 10000 ∧ s.overallLiveDensityBp ≤ 10000 := by
  dsimp only [summarizeFragmentPopulation]
  constructor
  · split
    · omega
    · exact Nat.min_le_left _ _
  · set live := (os.map (·.liveRows)).sum
    set del := (os.map (·.deletedRows)).sum
    by_cases h0 : live + del = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      exact div_mul_le_of_le (Nat.le_add_right live del)

theorem summarizeFragmentPopulation_nonEmpty_le_live (os : List FragmentOccupancy) :
    (summarizeFragmentPopulation os).nonEmptyFragments ≤
      (summarizeFragmentPopulation os).totalLiveRows := by
  dsimp only [summarizeFragmentPopulation]
  induction os with
  | nil => simp
  | cons o rest ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    by_cases hpos : 0 < o.liveRows
    · simp only [decide_eq_true_eq, hpos, ↓reduceIte, List.length_cons]
      omega
    · simp only [decide_eq_true_eq, hpos, ↓reduceIte]
      omega

private theorem foldl_min_le_init (xs : List FragmentOccupancy) (init : Nat) :
    xs.foldl (fun acc x => min acc x.liveRows) init ≤ init := by
  induction xs generalizing init with
  | nil => exact le_rfl
  | cons x rest ih =>
    simp only [List.foldl_cons]
    exact le_trans (ih (min init x.liveRows)) (Nat.min_le_left init x.liveRows)

private theorem foldl_min_le_mem (xs : List FragmentOccupancy) (init : Nat) :
    ∀ x ∈ xs, xs.foldl (fun acc y => min acc y.liveRows) init ≤ x.liveRows := by
  induction xs generalizing init with
  | nil => simp
  | cons a rest ih =>
    intro x hx
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact le_trans (foldl_min_le_init rest (min init x.liveRows)) (Nat.min_le_right init x.liveRows)
    · exact ih (min init a.liveRows) x hmem

private theorem foldl_max_occ_ge_init (xs : List FragmentOccupancy) (init : Nat) :
    init ≤ xs.foldl (fun acc x => max acc x.liveRows) init := by
  induction xs generalizing init with
  | nil => exact le_rfl
  | cons x rest ih =>
    simp only [List.foldl_cons]
    exact le_trans (Nat.le_max_left init x.liveRows) (ih (max init x.liveRows))

private theorem foldl_max_occ_ge_mem (xs : List FragmentOccupancy) (init : Nat) :
    ∀ x ∈ xs, x.liveRows ≤ xs.foldl (fun acc y => max acc y.liveRows) init := by
  induction xs generalizing init with
  | nil => simp
  | cons a rest ih =>
    intro x hx
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact le_trans (Nat.le_max_right init x.liveRows) (foldl_max_occ_ge_init rest (max init x.liveRows))
    · exact ih (max init a.liveRows) x hmem

private theorem sum_ge_len_mul_min (xs : List FragmentOccupancy) (m : Nat)
    (h : ∀ x ∈ xs, m ≤ x.liveRows) :
    xs.length * m ≤ (xs.map (·.liveRows)).sum := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.add_mul, Nat.one_mul]
    have hx := h x (List.mem_cons_self ..)
    have hr := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

private theorem sum_le_len_mul_max (xs : List FragmentOccupancy) (M : Nat)
    (h : ∀ x ∈ xs, x.liveRows ≤ M) :
    (xs.map (·.liveRows)).sum ≤ xs.length * M := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.add_mul, Nat.one_mul]
    have hx := h x (List.mem_cons_self ..)
    have hr := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

/-- Fundamental population envelope: `fragmentCount * minRows ≤ totalLiveRows ≤ fragmentCount * maxRows`. -/
theorem summarizeFragmentPopulation_row_envelope (os : List FragmentOccupancy) :
    let s := summarizeFragmentPopulation os
    s.fragmentCount * s.minRows ≤ s.totalLiveRows ∧
    s.totalLiveRows ≤ s.fragmentCount * s.maxRows := by
  dsimp only [summarizeFragmentPopulation]
  constructor
  · cases os with
    | nil => simp
    | cons o rest =>
      apply sum_ge_len_mul_min (o :: rest)
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact foldl_min_le_init rest x.liveRows
      · exact foldl_min_le_mem rest o.liveRows x hmem
  · apply sum_le_len_mul_max os
    intro x hx
    exact foldl_max_occ_ge_mem os 0 x hx

/-!
## #6 Heterogeneous Partition Layouts
-/

/-- Physical storage layout classification for a partition. -/
inductive PartitionLayoutKind where
  | rowOriented
  | columnar
  | sortedColumnar (sortCol : Nat)
  | hybrid
  deriving Repr, DecidableEq

/-- A single partition in a heterogeneous table layout, carrying its own physical layout kind,
fragment distributions, occupancy records, and provenance. -/
structure HeterogeneousPartition where
  identity : PartitionId
  layout : PartitionLayoutKind
  fragments : List FragmentDistribution
  occupancy : List FragmentOccupancy := []
  provenance : StatProvenance := {}

/-- A table composed of partitions that may have different physical layouts, fragment counts,
zone-map coverage, histogram resolutions, or statistical provenance. -/
structure HeterogeneousTableLayout where
  tableName : String
  partitions : List HeterogeneousPartition

/-- Physical specification of a partition before statistics collection. -/
structure PartitionSpec where
  identity : PartitionId
  layout : PartitionLayoutKind
  segments : List FragmentData
  rowCapacity : Nat := 1024
  byteCapacity : Nat := 65536
  numBuckets : Nat := 8
  mcvLimit : Nat := 10
  epoch : Nat := 0

/-- Build a `HeterogeneousPartition` from a `PartitionSpec`. -/
def collectHeterogeneousPartition (spec : PartitionSpec) : HeterogeneousPartition :=
  let frags := spec.segments.map fun s =>
    collectFragmentDistribution 0 s spec.numBuckets spec.mcvLimit spec.epoch
  let occs := spec.segments.map fun s =>
    FragmentOccupancy.ofFragmentData 0 s spec.rowCapacity spec.byteCapacity
  { identity := spec.identity
    layout := spec.layout
    fragments := frags
    occupancy := occs
    provenance := { method := .exact, epoch := spec.epoch, stale := false } }

/-- Build a `HeterogeneousTableLayout` from a list of heterogeneous `PartitionSpec`s. -/
def collectHeterogeneousTableLayout (tableName : String) (specs : List PartitionSpec) :
    HeterogeneousTableLayout :=
  { tableName := tableName
    partitions := specs.map collectHeterogeneousPartition }

/-- Logical table represented by a list of `PartitionSpec`s. -/
def concatPartitionSpecs (specs : List PartitionSpec) : Table :=
  specs.flatMap fun spec => concatFragments spec.segments

def HeterogeneousPartition.rowCount (hp : HeterogeneousPartition) : Nat :=
  fragmentsTotalRows hp.fragments

def HeterogeneousPartition.byteSize (hp : HeterogeneousPartition) : Nat :=
  fragmentsTotalBytes hp.fragments

def HeterogeneousPartition.hasFullZoneMaps (hp : HeterogeneousPartition) (col : Nat) : Bool :=
  hp.fragments.all fun f => (f.zone? col).isSome

def HeterogeneousPartition.filterEqInterval (hp : HeterogeneousPartition)
    (col : Nat) (v : Cell) : CardInterval :=
  aggregateFragmentIntervals hp.fragments fun f => f.prunedFilterEqInterval col v

def HeterogeneousPartition.filterGtInterval (hp : HeterogeneousPartition)
    (col : Nat) (c : ℚ) : CardInterval :=
  aggregateFragmentIntervals hp.fragments fun f => (f.columns col).filterGtInterval c

def HeterogeneousPartition.filterLtInterval (hp : HeterogeneousPartition)
    (col : Nat) (c : ℚ) : CardInterval :=
  aggregateFragmentIntervals hp.fragments fun f => (f.columns col).filterLtInterval c

def HeterogeneousPartition.filterIsNullInterval (hp : HeterogeneousPartition)
    (col : Nat) : CardInterval :=
  aggregateFragmentIntervals hp.fragments fun f => (f.columns col).filterIsNullInterval

def HeterogeneousTableLayout.totalRows (ht : HeterogeneousTableLayout) : Nat :=
  (ht.partitions.map (·.rowCount)).sum

def HeterogeneousTableLayout.totalBytes (ht : HeterogeneousTableLayout) : Nat :=
  (ht.partitions.map (·.byteSize)).sum

def HeterogeneousTableLayout.totalFragmentCount (ht : HeterogeneousTableLayout) : Nat :=
  (ht.partitions.map fun p => p.fragments.length).sum

def HeterogeneousTableLayout.isHomogeneous (ht : HeterogeneousTableLayout) : Bool :=
  match ht.partitions with
  | [] => true
  | p :: rest => rest.all fun q => q.layout == p.layout

def HeterogeneousTableLayout.filterEqInterval (ht : HeterogeneousTableLayout)
    (col : Nat) (v : Cell) : CardInterval :=
  ht.partitions.foldl (fun acc p => CardInterval.add acc (p.filterEqInterval col v))
    (CardInterval.exact 0)

def HeterogeneousTableLayout.filterGtInterval (ht : HeterogeneousTableLayout)
    (col : Nat) (c : ℚ) : CardInterval :=
  ht.partitions.foldl (fun acc p => CardInterval.add acc (p.filterGtInterval col c))
    (CardInterval.exact 0)

def HeterogeneousTableLayout.filterLtInterval (ht : HeterogeneousTableLayout)
    (col : Nat) (c : ℚ) : CardInterval :=
  ht.partitions.foldl (fun acc p => CardInterval.add acc (p.filterLtInterval col c))
    (CardInterval.exact 0)

def HeterogeneousTableLayout.filterIsNullInterval (ht : HeterogeneousTableLayout)
    (col : Nat) : CardInterval :=
  ht.partitions.foldl (fun acc p => CardInterval.add acc (p.filterIsNullInterval col))
    (CardInterval.exact 0)

/-- Project hierarchical layout row count onto a `Stats` record (reusing `SummonDB.Statistics.Distributions`). -/
def HeterogeneousTableLayout.applyToStats (ht : HeterogeneousTableLayout) (base : Stats) :
    Stats :=
  { base with
    rows := fun n => if n = ht.tableName then ht.totalRows else base.rows n }

theorem HeterogeneousTableLayout.applyToStats_other (ht : HeterogeneousTableLayout)
    (base : Stats) (n : String) (h : n ≠ ht.tableName) :
    (ht.applyToStats base).rows n = base.rows n := by
  simp [applyToStats, h]

theorem HeterogeneousTableLayout.totalRows_eq_concat (tableName : String)
    (specs : List PartitionSpec) :
    (collectHeterogeneousTableLayout tableName specs).totalRows =
      (concatPartitionSpecs specs).length := by
  unfold collectHeterogeneousTableLayout totalRows concatPartitionSpecs
  dsimp only
  induction specs with
  | nil => simp
  | cons spec rest ih =>
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append]
    rw [ih]
    congr 1
    exact fragmentsTotalRows_eq_concatFragments spec.segments spec.numBuckets spec.mcvLimit spec.epoch

theorem HeterogeneousTableLayout.filterEqInterval_sound (tableName : String)
    (specs : List PartitionSpec) (col : Nat) (v : Cell)
    (hvalid : ∀ spec ∈ specs, ∀ s ∈ spec.segments, s.Valid) :
    let ht := collectHeterogeneousTableLayout tableName specs
    (ht.filterEqInterval col v).WF ∧
    (ht.filterEqInterval col v).Contains
      ((concatPartitionSpecs specs).filter (test (.eq (.col col) (.lit v)))).length := by
  dsimp only [collectHeterogeneousTableLayout, filterEqInterval, concatPartitionSpecs]
  rw [List.foldl_map, filter_flatMap_length]
  have hwf := foldl_cardInterval_add_wf specs
    (fun spec => (collectHeterogeneousPartition spec).filterEqInterval col v)
    (CardInterval.exact 0) (CardInterval.exact_wf 0)
    (fun spec hspec =>
      (aggregateFragmentIntervals_eq_sound spec.segments col spec.numBuckets spec.mcvLimit
        spec.epoch v (hvalid spec hspec)).1)
  have hcont := foldl_cardInterval_add_contains specs
    (fun spec => (collectHeterogeneousPartition spec).filterEqInterval col v)
    (fun spec => ((concatFragments spec.segments).filter (test (.eq (.col col) (.lit v)))).length)
    (CardInterval.exact 0) 0 (CardInterval.exact_contains 0)
    (fun spec hspec =>
      (aggregateFragmentIntervals_eq_sound spec.segments col spec.numBuckets spec.mcvLimit
        spec.epoch v (hvalid spec hspec)).2)
  exact ⟨hwf, by simpa using hcont⟩

theorem HeterogeneousTableLayout.filterGtInterval_sound (tableName : String)
    (specs : List PartitionSpec) (col : Nat) (c : ℚ)
    (hpos : ∀ spec ∈ specs, 0 < spec.numBuckets) :
    let ht := collectHeterogeneousTableLayout tableName specs
    (ht.filterGtInterval col c).WF ∧
    (ht.filterGtInterval col c).Contains
      ((concatPartitionSpecs specs).filter (test (.gt (.col col) (.lit (.num c))))).length := by
  dsimp only [collectHeterogeneousTableLayout, filterGtInterval, concatPartitionSpecs]
  rw [List.foldl_map, filter_flatMap_length]
  have hpart : ∀ spec ∈ specs,
      let iv := (collectHeterogeneousPartition spec).filterGtInterval col c
      iv.WF ∧ iv.Contains ((concatFragments spec.segments).filter (test (.gt (.col col) (.lit (.num c))))).length := by
    intro spec hspec
    dsimp only [collectHeterogeneousPartition, HeterogeneousPartition.filterGtInterval,
      aggregateFragmentIntervals, concatFragments]
    rw [List.foldl_map, filter_flatMap_length]
    refine ⟨foldl_cardInterval_add_wf spec.segments _ (CardInterval.exact 0) (CardInterval.exact_wf 0)
      (fun s _ => (collectColumnDistribution_filterGt_sound s.rows col spec.numBuckets spec.mcvLimit
        spec.epoch (hpos spec hspec) c).1), ?_⟩
    have hc := foldl_cardInterval_add_contains spec.segments
      (fun s => ((collectFragmentDistribution 0 s spec.numBuckets spec.mcvLimit spec.epoch).columns col).filterGtInterval c)
      (fun s => (s.rows.filter (test (.gt (.col col) (.lit (.num c))))).length)
      (CardInterval.exact 0) 0 (CardInterval.exact_contains 0)
      (fun s _ => (collectColumnDistribution_filterGt_sound s.rows col spec.numBuckets spec.mcvLimit
        spec.epoch (hpos spec hspec) c).2)
    simpa using hc
  refine ⟨foldl_cardInterval_add_wf specs _ (CardInterval.exact 0) (CardInterval.exact_wf 0)
    (fun spec hspec => (hpart spec hspec).1), ?_⟩
  have hcont := foldl_cardInterval_add_contains specs
    (fun spec => (collectHeterogeneousPartition spec).filterGtInterval col c)
    (fun spec => ((concatFragments spec.segments).filter (test (.gt (.col col) (.lit (.num c))))).length)
    (CardInterval.exact 0) 0 (CardInterval.exact_contains 0)
    (fun spec hspec => (hpart spec hspec).2)
  simpa using hcont

theorem HeterogeneousTableLayout.filterLtInterval_sound (tableName : String)
    (specs : List PartitionSpec) (col : Nat) (c : ℚ)
    (hpos : ∀ spec ∈ specs, 0 < spec.numBuckets) :
    let ht := collectHeterogeneousTableLayout tableName specs
    (ht.filterLtInterval col c).WF ∧
    (ht.filterLtInterval col c).Contains
      ((concatPartitionSpecs specs).filter (test (.gt (.lit (.num c)) (.col col)))).length := by
  dsimp only [collectHeterogeneousTableLayout, filterLtInterval, concatPartitionSpecs]
  rw [List.foldl_map, filter_flatMap_length]
  have hpart : ∀ spec ∈ specs,
      let iv := (collectHeterogeneousPartition spec).filterLtInterval col c
      iv.WF ∧ iv.Contains ((concatFragments spec.segments).filter (test (.gt (.lit (.num c)) (.col col)))).length := by
    intro spec hspec
    dsimp only [collectHeterogeneousPartition, HeterogeneousPartition.filterLtInterval,
      aggregateFragmentIntervals, concatFragments]
    rw [List.foldl_map, filter_flatMap_length]
    refine ⟨foldl_cardInterval_add_wf spec.segments _ (CardInterval.exact 0) (CardInterval.exact_wf 0)
      (fun s _ => (collectColumnDistribution_filterLt_sound s.rows col spec.numBuckets spec.mcvLimit
        spec.epoch (hpos spec hspec) c).1), ?_⟩
    have hc := foldl_cardInterval_add_contains spec.segments
      (fun s => ((collectFragmentDistribution 0 s spec.numBuckets spec.mcvLimit spec.epoch).columns col).filterLtInterval c)
      (fun s => (s.rows.filter (test (.gt (.lit (.num c)) (.col col)))).length)
      (CardInterval.exact 0) 0 (CardInterval.exact_contains 0)
      (fun s _ => (collectColumnDistribution_filterLt_sound s.rows col spec.numBuckets spec.mcvLimit
        spec.epoch (hpos spec hspec) c).2)
    simpa using hc
  refine ⟨foldl_cardInterval_add_wf specs _ (CardInterval.exact 0) (CardInterval.exact_wf 0)
    (fun spec hspec => (hpart spec hspec).1), ?_⟩
  have hcont := foldl_cardInterval_add_contains specs
    (fun spec => (collectHeterogeneousPartition spec).filterLtInterval col c)
    (fun spec => ((concatFragments spec.segments).filter (test (.gt (.lit (.num c)) (.col col)))).length)
    (CardInterval.exact 0) 0 (CardInterval.exact_contains 0)
    (fun spec hspec => (hpart spec hspec).2)
  simpa using hcont

theorem HeterogeneousTableLayout.filterIsNullInterval_sound (tableName : String)
    (specs : List PartitionSpec) (col : Nat) :
    let ht := collectHeterogeneousTableLayout tableName specs
    (ht.filterIsNullInterval col).WF ∧
    (ht.filterIsNullInterval col).Contains
      ((concatPartitionSpecs specs).filter (test (.isNull (.col col)))).length := by
  dsimp only [collectHeterogeneousTableLayout, filterIsNullInterval, concatPartitionSpecs]
  rw [List.foldl_map, filter_flatMap_length]
  have hpart : ∀ spec ∈ specs,
      let iv := (collectHeterogeneousPartition spec).filterIsNullInterval col
      iv.WF ∧ iv.Contains ((concatFragments spec.segments).filter (test (.isNull (.col col)))).length := by
    intro spec _
    dsimp only [collectHeterogeneousPartition, HeterogeneousPartition.filterIsNullInterval,
      aggregateFragmentIntervals, concatFragments]
    rw [List.foldl_map, filter_flatMap_length]
    refine ⟨foldl_cardInterval_add_wf spec.segments _ (CardInterval.exact 0) (CardInterval.exact_wf 0)
      (fun s _ => (collectColumnDistribution_filterIsNull_sound s.rows col spec.numBuckets spec.mcvLimit
        spec.epoch).1), ?_⟩
    have hc := foldl_cardInterval_add_contains spec.segments
      (fun s => ((collectFragmentDistribution 0 s spec.numBuckets spec.mcvLimit spec.epoch).columns col).filterIsNullInterval)
      (fun s => (s.rows.filter (test (.isNull (.col col)))).length)
      (CardInterval.exact 0) 0 (CardInterval.exact_contains 0)
      (fun s _ => (collectColumnDistribution_filterIsNull_sound s.rows col spec.numBuckets spec.mcvLimit
        spec.epoch).2)
    simpa using hc
  refine ⟨foldl_cardInterval_add_wf specs _ (CardInterval.exact 0) (CardInterval.exact_wf 0)
    (fun spec hspec => (hpart spec hspec).1), ?_⟩
  have hcont := foldl_cardInterval_add_contains specs
    (fun spec => (collectHeterogeneousPartition spec).filterIsNullInterval col)
    (fun spec => ((concatFragments spec.segments).filter (test (.isNull (.col col)))).length)
    (CardInterval.exact 0) 0 (CardInterval.exact_contains 0)
    (fun spec hspec => (hpart spec hspec).2)
  simpa using hcont

/-- Soundness of range-filter aggregation across heterogeneous partitions even when
partitions mix exact and unverified (sampled/stale) provenance, provided each unverified
fragment's `rowCount` matches its segment's actual row count. -/
theorem HeterogeneousTableLayout.mixedProvenance_filterGt_sound
    (entries : List (HeterogeneousPartition × List FragmentData)) (col : Nat) (c : ℚ)
    (hpart : ∀ e ∈ entries,
      (e.1.filterGtInterval col c).WF ∧
      (e.1.filterGtInterval col c).Contains
        ((concatFragments e.2).filter (test (.gt (.col col) (.lit (.num c))))).length) :
    let ht : HeterogeneousTableLayout := { tableName := "", partitions := entries.map Prod.fst }
    (ht.filterGtInterval col c).WF ∧
    (ht.filterGtInterval col c).Contains
      ((entries.flatMap fun e => concatFragments e.2).filter
        (test (.gt (.col col) (.lit (.num c))))).length := by
  dsimp only [filterGtInterval]
  rw [List.foldl_map, filter_flatMap_length]
  refine ⟨foldl_cardInterval_add_wf entries (fun e => e.1.filterGtInterval col c)
    (CardInterval.exact 0) (CardInterval.exact_wf 0) (fun e he => (hpart e he).1), ?_⟩
  have hcont := foldl_cardInterval_add_contains entries
    (fun e => e.1.filterGtInterval col c)
    (fun e => ((concatFragments e.2).filter (test (.gt (.col col) (.lit (.num c))))).length)
    (CardInterval.exact 0) 0 (CardInterval.exact_contains 0)
    (fun e he => (hpart e he).2)
  simpa using hcont

end SummonDB.Statistics
