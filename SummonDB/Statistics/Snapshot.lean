import SummonDB.Statistics.ZoneSummary
import SummonDB.Statistics.Provider
import SummonDB.Metadata.Evidence

namespace SummonDB.Statistics

/-!
# Format-Agnostic Snapshot & Zone-Map Statistics Bridge

Bridges table-snapshot metadata (manifest fragment record counts, delete-file coverage,
and per-column `ZoneSummary` bounds) directly into `Metadata.Evidence` (`BaseScanEvidence`,
`EvidenceBundle`) and `Statistics` (`Stats`, `StatsProvider`) without engine-specific
adapters.

Key properties:
- **Safe delete handling**: `FragmentMeta.visibleBound` delegates to `resolveVisibleBound`,
  yielding an exact count only when no equality deletes apply and deleted positions are
  resolved, and an upper bound otherwise.
- **Monoidal aggregation**: `SnapshotTableMeta.visibleBound` folds fragment bounds via
  `CardBound.add` from `CardBound.exact 0`, producing an exact sum when all fragments are
  exact and a sound interval/upper bound otherwise.
- **Unconditional acceptance & revalidation**: every `BaseScanEvidence` produced from
  `SnapshotTableMeta` is internally consistent and accepted, and `toEvidenceBundle`
  revalidates against the table snapshot bindings.
-/

/-- Metadata summary for a single physical data fragment within a table snapshot. -/
structure FragmentMeta where
  /-- Unique fragment identifier (e.g., object path or fragment id). -/
  fragmentId : String
  /-- Total physical records stored in the fragment before applying deletes. -/
  physicalRecords : Nat
  /-- Distinct deleted row positions resolved against this fragment, if known. -/
  deletedPositions : Option Nat := some 0
  /-- Whether any equality-delete files apply to this fragment. -/
  hasEqualityDeletes : Bool := false
  /-- Encoded storage size in bytes. -/
  byteSize : Nat := 0
  /-- Per-column zone summaries indexed by column ordinal. -/
  zones : List (Nat × ZoneSummary) := []
  deriving Repr, DecidableEq, Hashable

namespace FragmentMeta

/-- Certified visible row-count bound for a single fragment. -/
def visibleBound (f : FragmentMeta) : CardBound :=
  resolveVisibleBound f.physicalRecords f.deletedPositions f.hasEqualityDeletes

/-- Estimated visible row count for cost estimation (exact when known, else upper bound). -/
def estimatedVisibleRows (f : FragmentMeta) : Nat :=
  f.visibleBound.upper.getD f.physicalRecords

/-- Conservative zone-map pruning decision for `f` on predicate `pred` using all recorded zones. -/
def decide (f : FragmentMeta) (pred : Pred) : FragmentDecision :=
  decideFragment { rows := [], zones := f.zones, byteSize := f.byteSize } pred

/-- Conservative zone-map pruning decision for `f` on predicate `pred` using only column `col`. -/
def isPrunableOn (f : FragmentMeta) (col : Nat) (pred : Pred) : Bool :=
  match f.zones.lookup col with
  | some zm =>
    decideFragment { rows := [], zones := [(col, zm)], byteSize := f.byteSize } pred == .skip
  | none => false

/-- Whether `f` is certified prunable under `pred` using any of its recorded zone summaries. -/
def isPrunable (f : FragmentMeta) (pred : Pred) : Bool :=
  f.decide pred == .skip

theorem visibleBound_no_deletes (f : FragmentMeta)
    (hdel : f.deletedPositions = some 0) (heq : f.hasEqualityDeletes = false) :
    f.visibleBound = CardBound.exact f.physicalRecords := by
  simp [visibleBound, hdel, heq, resolveVisibleBound_no_deletes]

theorem visibleBound_upper_some (f : FragmentMeta) :
    ∃ u, f.visibleBound.upper = some u ∧ f.visibleBound.lower ≤ u := by
  unfold visibleBound resolveVisibleBound
  cases f.hasEqualityDeletes with
  | true =>
    exact ⟨f.physicalRecords, rfl, Nat.zero_le _⟩
  | false =>
    cases f.deletedPositions with
    | none =>
      exact ⟨f.physicalRecords, rfl, Nat.zero_le _⟩
    | some d =>
      exact ⟨f.physicalRecords - d, rfl, Nat.le_refl _⟩

theorem visibleBound_upper_le_physical (f : FragmentMeta) {u : Nat}
    (hu : f.visibleBound.upper = some u) : u ≤ f.physicalRecords :=
  resolveVisibleBound_upper_le f.physicalRecords f.deletedPositions f.hasEqualityDeletes hu

theorem isPrunableOn_sound {f : FragmentMeta} {col : Nat} {zm : ZoneSummary} {rows : Table}
    {pred : Pred} (hlook : f.zones.lookup col = some zm) (hvalid : zm.Valid col rows)
    (hprune : f.isPrunableOn col pred = true) {r : Row} (hr : r ∈ rows) :
    test pred r = false := by
  unfold isPrunableOn at hprune
  rw [hlook] at hprune
  have hskip :
      decideFragment { rows := rows, zones := [(col, zm)], byteSize := f.byteSize } pred = .skip := by
    have hdec :
        decideFragment { rows := [], zones := [(col, zm)], byteSize := f.byteSize } pred = .skip :=
      beq_iff_eq.mp hprune
    have heq :
        ∀ p, decideFragment { rows := rows, zones := [(col, zm)], byteSize := f.byteSize } p =
             decideFragment { rows := [], zones := [(col, zm)], byteSize := f.byteSize } p := by
      intro p
      induction p with
      | const b => cases b <;> rfl
      | isNull e => cases e <;> rfl
      | eq e1 e2 => cases e1 <;> cases e2 <;> rfl
      | and p1 p2 ih1 ih2 => simp [decideFragment, ih1, ih2]
      | or p1 p2 ih1 ih2 => simp [decideFragment, ih1, ih2]
      | _ => rfl
    rw [heq pred]
    exact hdec
  have hfvalid : FragmentData.Valid { rows := rows, zones := [(col, zm)], byteSize := f.byteSize } := by
    intro c z hmem
    simp only [List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩
    exact hvalid
  exact decideFragment_skip_sound hfvalid hskip hr

end FragmentMeta

/-- Merge two `TableConstraints` records by tightening bounds and combining per-table lists. -/
def mergeTableConstraints (a b : DAG.TableConstraints) : DAG.TableConstraints where
  bounds name := (a.bounds name).meet (b.bounds name)
  nonNull name := a.nonNull name ++ b.nonNull name
  keys name := a.keys name ++ b.keys name
  fds name := a.fds name ++ b.fds name

/-- Format-agnostic snapshot metadata for a single logical table. -/
structure SnapshotTableMeta where
  /-- Logical table name as referenced by scan operators. -/
  tableName : String
  /-- Pinned snapshot identity and delete-file coverage for revalidation. -/
  binding : SnapshotBinding
  /-- Physical data fragments belonging to this snapshot. -/
  fragments : List FragmentMeta := []
  /-- Optional catalog constraints scoped to this table or snapshot. -/
  constraints : Option DAG.TableConstraints := none

namespace SnapshotTableMeta

/-- Total physical records across all fragments in `t`. -/
def totalPhysicalRecords (t : SnapshotTableMeta) : Nat :=
  (t.fragments.map (·.physicalRecords)).sum

/-- Total encoded storage bytes across all fragments in `t`. -/
def totalByteSize (t : SnapshotTableMeta) : Nat :=
  (t.fragments.map (·.byteSize)).sum

/-- Aggregate certified visible row-count bound across all fragments in `t`.
    Yields an exact sum when all fragments are exact and a sound interval/upper bound otherwise. -/
def visibleBound (t : SnapshotTableMeta) : CardBound :=
  t.fragments.foldl (fun acc f => acc.add f.visibleBound) (CardBound.exact 0)

/-- Estimated visible row count for cost estimation (exact when known, else upper bound). -/
def estimatedVisibleRows (t : SnapshotTableMeta) : Nat :=
  t.visibleBound.upper.getD t.totalPhysicalRecords

private theorem foldl_add_exact (fs : List FragmentMeta) (acc : Nat)
    (hall : ∀ f ∈ fs, f.deletedPositions = some 0 ∧ f.hasEqualityDeletes = false) :
    fs.foldl (fun b f => b.add f.visibleBound) (CardBound.exact acc) =
      CardBound.exact (acc + (fs.map (·.physicalRecords)).sum) := by
  induction fs generalizing acc with
  | nil => simp
  | cons f fs ih =>
    have hf := hall f (List.mem_cons_self ..)
    have hfs : ∀ g ∈ fs, g.deletedPositions = some 0 ∧ g.hasEqualityDeletes = false :=
      fun g hg => hall g (List.mem_cons_of_mem _ hg)
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [FragmentMeta.visibleBound_no_deletes f hf.1 hf.2]
    have hadd : (CardBound.exact acc).add (CardBound.exact f.physicalRecords) =
        CardBound.exact (acc + f.physicalRecords) := by
      simp [CardBound.add, CardBound.exact, CardBound.optAdd]
    rw [hadd, ih (acc + f.physicalRecords) hfs, Nat.add_assoc]

/-- When every fragment in `t` has resolved zero deletes and no equality deletes,
    `t.visibleBound` is the exact sum of physical records across all fragments. -/
theorem visibleBound_exact_of_all_no_deletes (t : SnapshotTableMeta)
    (hall : ∀ f ∈ t.fragments, f.deletedPositions = some 0 ∧ f.hasEqualityDeletes = false) :
    t.visibleBound = CardBound.exact t.totalPhysicalRecords := by
  simpa [visibleBound, totalPhysicalRecords] using foldl_add_exact t.fragments 0 hall

private theorem foldl_add_upper_ge_lower (fs : List FragmentMeta) (init : CardBound)
    (hinit : ∃ u, init.upper = some u ∧ init.lower ≤ u) :
    ∃ u, (fs.foldl (fun b f => b.add f.visibleBound) init).upper = some u ∧
      (fs.foldl (fun b f => b.add f.visibleBound) init).lower ≤ u := by
  induction fs generalizing init with
  | nil => exact hinit
  | cons f fs ih =>
    rcases hinit with ⟨u0, hu0, hle0⟩
    rcases f.visibleBound_upper_some with ⟨uf, huf, hlef⟩
    apply ih
    refine ⟨u0 + uf, ?_, Nat.add_le_add hle0 hlef⟩
    simp [CardBound.add, CardBound.optAdd, hu0, huf]

theorem visibleBound_upper_some (t : SnapshotTableMeta) :
    ∃ u, t.visibleBound.upper = some u ∧ t.visibleBound.lower ≤ u :=
  foldl_add_upper_ge_lower t.fragments (CardBound.exact 0) ⟨0, rfl, Nat.le_refl 0⟩

/-- Convert snapshot table metadata into certified `BaseScanEvidence`. -/
def toBaseScanEvidence (t : SnapshotTableMeta) : BaseScanEvidence :=
  let b := t.visibleBound
  { source := t.tableName
    binding := t.binding
    bound := b
    exactCount := b.exact?
    rejection := none }

/-- Every `BaseScanEvidence` produced from `SnapshotTableMeta` is internally consistent and accepted. -/
theorem toBaseScanEvidence_accepted (t : SnapshotTableMeta) :
    t.toBaseScanEvidence.isAccepted = true := by
  rcases t.visibleBound_upper_some with ⟨u, hu, hle⟩
  unfold toBaseScanEvidence BaseScanEvidence.isAccepted BaseScanEvidence.isConsistent
  simp only [Option.isNone_none, Bool.true_and, hu, Option.all_some, decide_eq_true_eq]
  cases h : t.visibleBound.exact? with
  | none =>
    simpa [Bool.and_true] using hle
  | some n =>
    simp only [CardBound.exact?, hu] at h
    split at h
    · rename_i heq
      injection h with hnu
      have hlu : t.visibleBound.lower = u := beq_iff_eq.mp heq
      subst hnu
      simp [hlu]
    · cases h

/-- Build a snapshot-scoped `EvidenceBundle` from a list of table snapshot metadata records. -/
def toEvidenceBundle (tables : List SnapshotTableMeta)
    (useExactCounts : Bool := false) : EvidenceBundle :=
  let mergedConstraints :=
    tables.foldl (fun acc t =>
      match t.constraints with
      | some cs => mergeTableConstraints acc cs
      | none => acc) DAG.TableConstraints.none
  { base := tables.map SnapshotTableMeta.toBaseScanEvidence
    constraints := mergedConstraints
    useExactCounts := useExactCounts }

theorem toEvidenceBundle_dependencies (tables : List SnapshotTableMeta)
    (useExactCounts : Bool := false) :
    (toEvidenceBundle tables useExactCounts).dependencies = tables.map (·.binding) := by
  simp [toEvidenceBundle, EvidenceBundle.dependencies, toBaseScanEvidence, List.map_map,
    Function.comp_def]

/-- The `EvidenceBundle` constructed from `tables` revalidates against the live snapshot
    bindings of those tables. -/
theorem toEvidenceBundle_revalidates (tables : List SnapshotTableMeta)
    (useExactCounts : Bool := false) :
    (toEvidenceBundle tables useExactCounts).revalidates (tables.map (·.binding)) = true := by
  rw [← toEvidenceBundle_dependencies tables useExactCounts]
  exact EvidenceBundle.revalidates_dependencies _

/-- Fragments in `t` certified prunable on `pred` using the zone summary of column `col`. -/
def prunableFragments (t : SnapshotTableMeta) (col : Nat) (pred : Pred) : List FragmentMeta :=
  t.fragments.filter fun f => f.isPrunableOn col pred

/-- Fragments in `t` certified prunable on `pred` using any recorded zone summary. -/
def prunableFragmentsAll (t : SnapshotTableMeta) (pred : Pred) : List FragmentMeta :=
  t.fragments.filter fun f => f.isPrunable pred

/-- Fragments in `t` that cannot be pruned by zone maps on `pred`. -/
def retainedFragments (t : SnapshotTableMeta) (pred : Pred) : List FragmentMeta :=
  t.fragments.filter fun f => !f.isPrunable pred

theorem prunableFragments_length_le (t : SnapshotTableMeta) (col : Nat) (pred : Pred) :
    (t.prunableFragments col pred).length ≤ t.fragments.length :=
  List.length_filter_le _ _

/-- Zone-map selectivity estimate in basis points (`0..10000`) based on the fraction of
    physical records in non-pruned fragments. Returns `10000` if `t` has no physical records. -/
def zoneSelectivityBp (t : SnapshotTableMeta) (pred : Pred) : Nat :=
  let total := t.totalPhysicalRecords
  if total == 0 then 10000
  else
    let kept := ((t.retainedFragments pred).map (·.physicalRecords)).sum
    min 10000 (kept * 10000 / total)

theorem zoneSelectivityBp_le (t : SnapshotTableMeta) (pred : Pred) :
    t.zoneSelectivityBp pred ≤ 10000 := by
  unfold zoneSelectivityBp
  dsimp only
  split
  · exact Nat.le_refl 10000
  · exact Nat.min_le_left _ _

/-- Aggregate numeric column bounds from fragment zone summaries for `col`. -/
def columnStats (t : SnapshotTableMeta) (col : Nat) : ColumnStats :=
  let mins := t.fragments.filterMap fun f =>
    (f.zones.lookup col).bind fun zm => zm.bounds.bind fun b => b.1.number?
  let maxs := t.fragments.filterMap fun f =>
    (f.zones.lookup col).bind fun zm => zm.bounds.bind fun b => b.2.number?
  let lo := match mins with
    | [] => none
    | x :: xs => some (xs.foldl min x)
  let hi := match maxs with
    | [] => none
    | x :: xs => some (xs.foldl max x)
  { lower := lo, upper := hi }

/-- Project a list of `SnapshotTableMeta` records into a standard `SummonDB.Stats` record,
    populating `rows` from visible row estimates and `columns` from fragment zone summaries,
    and falling back to `fallback` for unknown tables. -/
def toStats (tables : List SnapshotTableMeta)
    (fallback : Stats := { rows := fun _ => 0 }) : Stats where
  rows name :=
    match tables.find? (fun t => t.tableName == name) with
    | some t => t.estimatedVisibleRows
    | none => fallback.rows name
  columns name col :=
    match tables.find? (fun t => t.tableName == name) with
    | some t =>
      let cs := t.columnStats col
      let fb := fallback.columns name col
      { distinct := cs.distinct.orElse (fun _ => fb.distinct)
        lower := cs.lower.orElse (fun _ => fb.lower)
        upper := cs.upper.orElse (fun _ => fb.upper) }
    | none => fallback.columns name col
  selectivity := fallback.selectivity
  refine := fallback.refine

theorem toStats_rows_fallback (tables : List SnapshotTableMeta) (fallback : Stats)
    {name : String} (hmiss : ∀ t ∈ tables, t.tableName ≠ name) :
    (toStats tables fallback).rows name = fallback.rows name := by
  unfold toStats
  have hnone : tables.find? (fun t => t.tableName == name) = none := by
    apply List.find?_eq_none.mpr
    intro t ht
    simp [hmiss t ht]
  simp [hnone]

/-- Construct a `StatsProvider` backed by snapshot table metadata, wiring both `base` stats
    and certified `uncertainty` bounds from `SnapshotTableMeta.visibleBound`. -/
def toStatsProvider (tables : List SnapshotTableMeta)
    (fallback : Stats := { rows := fun _ => 0 }) : StatsProvider where
  base := toStats tables fallback
  uncertainty name := (tables.find? (fun t => t.tableName == name)).map SnapshotTableMeta.visibleBound

end SnapshotTableMeta

end SummonDB.Statistics
