import SummonDB.Statistics.Provider
import SummonDB.Statistics.Hierarchical
import SummonDB.Statistics.RelationshipsExt
import SummonDB.Statistics.DomainCorrelation
import SummonDB.Statistics.PhysicalStats
import SummonDB.Statistics.StreamingStats
import SummonDB.Statistics.Uncertainty

namespace SummonDB.Statistics

/-!
# Table-Format / Iceberg Statistics Integration

Wires all `#1–#48` statistics modules into `StatsProvider` in a backward-compatible way
without altering any existing `StatsProvider` or `Stats` theorem signature:

- **Hierarchical (`#1–#6`)**: partition & fragment distributions populate `StatsProvider.fragments`
  so `filterRows` and `access` automatically use per-fragment pruning and rollup.
- **Relationships (`#7–#14`)**: range-overlap & key-overlap helpers feed join cardinality refinement.
- **Domain & Correlation (`#15–#22`)**: Iceberg transform distributions (`bucket`, `trunc`,
  `extract`, `hash`) and conditional NDV/FD summaries.
- **Physical (`#23–#30`)**: encoded vs decoded column widths feed `StatsProvider.columnBytes`
  (when `useEncodedWidths = true`, compressed on-disk widths drive `Cost`/`Optimizer` scan &
  shuffle sizing); clustering quality and worker load feed `StorageSample` & `ObservedCost`.
- **Streaming / Versioned (`#31–#40`)**: snapshot overlap & unchanged fragment ratios between
  consecutive snapshots.
- **Uncertainty (`#41–#48`)**: interval bounds populate `StatsProvider.uncertainty`.
-/

/-- Per-column physical encoding metadata for a table-format column. -/
structure FormatColumnMeta where
  col : Nat
  decodedAvgBytes : Nat
  encodedAvgBytes : Option Nat := none
  encoding : ColumnEncoding := .plain
  transform : Option ColumnTransform := none
  deriving Repr, DecidableEq

/-- Effective byte width for planning: uses compressed/encoded width when requested and present,
otherwise decoded in-memory width. -/
def FormatColumnMeta.effectiveBytes (m : FormatColumnMeta) (useEncoded : Bool) : Nat :=
  if useEncoded then m.encodedAvgBytes.getD m.decodedAvgBytes else m.decodedAvgBytes

/-- Metadata for a single data-file fragment (e.g., an Iceberg Parquet data file in a manifest). -/
structure FormatFragmentMeta where
  id : String
  partitionKey : Option String := none
  data : FragmentData
  epoch : Nat := 0
  layout : Option String := none
  capacity : Option Nat := none
  encodedColBytes : Option (List Nat) := none
  worker : Option String := none
  numBuckets : Nat := 8
  mcvLimit : Nat := 10
  deriving Repr, DecidableEq

/-- Snapshot-level table metadata unifying Iceberg manifest/fragment stats with physical widths
and optional prior-snapshot manifest identifiers for incremental reuse analysis. -/
structure FormatTableMeta where
  name : String
  epoch : Nat := 0
  fragments : List FormatFragmentMeta := []
  columnMeta : List FormatColumnMeta := []
  /-- Prior snapshot's `(fragmentId, epoch)` manifest entries for `#34` stability calculation. -/
  previousManifest : List (String × Nat) := []
  /-- Optional explicit row width (defaults to first fragment row length). -/
  width? : Option Nat := none
  /-- Optional explicit uncertainty bound for `#41–#48` planning. -/
  uncertainty? : Option CardBound := none
  numBuckets : Nat := 8
  mcvLimit : Nat := 10
  deriving Repr, DecidableEq

/-- All rows across the fragments of a `FormatTableMeta`. -/
def FormatTableMeta.allRows (m : FormatTableMeta) : Table :=
  concatFragments (m.fragments.map (·.data))

/-- Current manifest entries `(fragmentId, epoch)` for `#34` fragment stability. -/
def FormatTableMeta.currentManifest (m : FormatTableMeta) : List (String × Nat) :=
  m.fragments.map fun f => (f.id, f.epoch)

/-- Snapshot stability between `previousManifest` and `currentManifest` (`#34`). -/
def FormatTableMeta.stability (m : FormatTableMeta) : FragmentStability :=
  fragmentStability m.previousManifest m.currentManifest
    { method := .exact, epoch := m.epoch, stale := false }

/-- Inferred schema width of a `FormatTableMeta`. -/
def FormatTableMeta.width (m : FormatTableMeta) : Nat :=
  match m.width? with
  | some w => w
  | none =>
    match m.allRows.head? with
    | some r => r.length
    | none => (m.columnMeta.map (·.col)).foldl max 0

/-- Build a `TableProfile` for the full snapshot of `m`. -/
def FormatTableMeta.profile (m : FormatTableMeta) : TableProfile :=
  collectTableProfile m.name m.allRows m.numBuckets m.mcvLimit m.epoch

/-- Build hierarchical `FragmentProfile` entries from all fragments in `m`.
Stamped with the table's active snapshot epoch `m.epoch` so `complete` and `StatsProvider.access`
recognize immutable files written in earlier snapshots as part of the current snapshot. -/
def FormatTableMeta.fragmentProfiles (m : FormatTableMeta) : List FragmentProfile :=
  m.fragments.map fun f =>
    .node (collectTableProfile f.id f.data.rows f.numBuckets f.mcvLimit m.epoch) []

/-- Compute column clustering quality in basis points (`#26`) across the table's fragments. -/
def FormatTableMeta.clusteringQualityBp (m : FormatTableMeta) (col : Nat) : Nat :=
  Statistics.clusteringQualityBp (m.fragments.map (·.data)) col

/-- Exact zone-map-pruned access estimate (`#28/#29`) for predicate `p` over `m.fragments`. -/
def FormatTableMeta.accessEstimate (m : FormatTableMeta) (p : Pred) : PredicateAccessEstimate :=
  exactPredicateAccess p (m.fragments.map (·.data)) m.epoch

/-- Collect a `TransformDistribution` (`#21`) for a column transform (e.g., Iceberg `bucket`,
`trunc`, `extract`, `hash`) over the table snapshot. -/
def FormatTableMeta.transformDist (m : FormatTableMeta) (col : Nat) (tr : ColumnTransform) :
    TransformDistribution :=
  collectTransformDistribution m.allRows col tr m.numBuckets m.mcvLimit m.epoch

/-- Derive effective per-column byte width (`#24`) from `columnMeta` or live decoded data. -/
def FormatTableMeta.columnBytes? (m : FormatTableMeta) (col : Nat) (useEncoded : Bool := true) :
    Option Nat :=
  match m.columnMeta.find? (·.col == col) with
  | some cm => some (cm.effectiveBytes useEncoded)
  | none =>
    if useEncoded then
      let encodedSums := m.fragments.filterMap fun f => f.encodedColBytes.bind (·[col]?)
      let totalRows := m.allRows.length
      if encodedSums.isEmpty || totalRows == 0 then meanColumnBytes m.allRows col
      else some (max 1 ((encodedSums.sum + totalRows - 1) / totalRows))
    else
      meanColumnBytes m.allRows col

/-- Build a `StorageSample` for fragment `fragId` in `m`.
Stamped with `m.epoch` so `StatsProvider.access` accepts unchanged files from prior snapshots. -/
def FormatTableMeta.storageSample? (m : FormatTableMeta) (fragId : String) :
    Option StorageSample :=
  (m.fragments.find? (·.id == fragId)).map fun f =>
    { epoch := m.epoch
      layout := f.layout
      capacity := f.capacity
      encoded := f.encodedColBytes
      worker := f.worker
      data := some f.data.rows }

/-- Build a `StatsProvider` from a list of `FormatTableMeta` entries.
When `useEncodedWidths = true`, compressed/encoded column widths flow into
`StatsProvider.columnBytes` (and therefore `PlanStats.rowBytes` and `Cost.RowSizing`). -/
def StatsProvider.ofFormatTables (tables : List FormatTableMeta)
    (useEncodedWidths : Bool := true) (defaultSelectivityBp : Nat := 5000) : StatsProvider :=
  let db : DB := fun name =>
    match tables.find? (·.name == name) with
    | some m => m.allRows
    | none => []
  let lookupTable (name : String) : Option FormatTableMeta := tables.find? (·.name == name)
  { base := sourceStats db
    width := fun name => (lookupTable name).map (·.width)
    columnBytes := fun name col => (lookupTable name).bind (·.columnBytes? col useEncodedWidths)
    fragments := fun name => ((lookupTable name).map (·.fragmentProfiles)).getD []
    profiles := fun name => (lookupTable name).map (·.profile)
    storage := fun name fragId => (lookupTable name).bind (·.storageSample? fragId)
    uncertainty := fun name => (lookupTable name).bind (·.uncertainty?)
    defaultSelectivityBp := defaultSelectivityBp }

/-- Compute the cross-table range-overlap summary (`#18`) between `left.lc` and `right.rc`. -/
def FormatTableMeta.rangeOverlapWith (left right : FormatTableMeta) (lc rc : Nat) :
    RangeOverlapStats :=
  collectRangeOverlap left.allRows right.allRows lc rc (max left.epoch right.epoch)

/-- Total row count across `FormatTableMeta.allRows` matches sum of fragment row counts. -/
theorem FormatTableMeta.allRows_length (m : FormatTableMeta) :
    m.allRows.length = (m.fragments.map (·.data.rows.length)).sum := by
  unfold FormatTableMeta.allRows
  rw [concatFragments_length, List.map_map]
  rfl

/-- Using encoded widths never increases byte width when every encoded column is at most
as wide as its decoded representation. -/
theorem FormatColumnMeta.effectiveBytes_encoded_le_decoded (m : FormatColumnMeta)
    (hle : ∀ e, m.encodedAvgBytes = some e → e ≤ m.decodedAvgBytes) :
    m.effectiveBytes true ≤ m.effectiveBytes false := by
  unfold FormatColumnMeta.effectiveBytes
  cases he : m.encodedAvgBytes with
  | none => exact le_rfl
  | some e => exact hle e he

end SummonDB.Statistics
