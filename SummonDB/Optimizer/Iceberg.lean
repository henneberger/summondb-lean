import SummonDB.Optimizer
import SummonDB.Statistics.FormatStats
import SummonDB.Cost.Subdivision
import SummonDB.Storage.Pruning.Segments
import SummonDB.Stream.Updates.Delta
import SummonDB.Optimizer.DistributionAware
import SummonDB.Optimizer.VersionedIncremental
import SummonDB.Optimizer.MultiRootSharing

namespace SummonDB.Optimizer.Iceberg

open SummonDB
open SummonDB.DAG
open SummonDB.Statistics
open SummonDB.Cost
open SummonDB.Storage

/-!
# End-to-End Iceberg Integration Layer

Bridges `Storage` (`Segment`, `ColZoneMap`), `Stream` (`Delta`), `Statistics`
(`FormatTableMeta`, `StatsProvider`, `#1–#48`), `Cost` (`Subdivision`, `#46–#50`),
and certified storage/incremental/multi-root rewrite rules into `Optimizer`.

Note: This module does NOT define a duplicate `Option (OptimizationResult ...)` entry
point. Use `IcebergCatalog.toOptimizer` and call standard `Optimizer.optimize`.
-/

/-! ## Layer Adapters (Zero-Cost Conversions with Soundness Theorems) -/

/-- Convert a `Storage.ColZoneMap` to a pure `Statistics.ZoneSummary`. -/
def zoneSummaryOfColZoneMap (zm : ColZoneMap) : ZoneSummary :=
  { bounds := zm.bounds
    hasNull := zm.hasNull
    rowCount := zm.rowCount
    nullCount := zm.nullCount }

/-- Convert a `Storage.Segment` to a pure `Statistics.FragmentData`. -/
def fragmentDataOfSegment (seg : Segment) : FragmentData :=
  { rows := seg.rows
    zones := seg.zones.map fun (col, zm) => (col, zoneSummaryOfColZoneMap zm)
    byteSize := seg.byteSize }

/-- Convert a `Stream.Delta` to a pure `Statistics.StatDelta`. -/
def statDeltaOfStreamDelta (d : Stream.Delta) : StatDelta :=
  d.map fun c => ⟨c.row, c.weight⟩

theorem statCellLe_eq_storage_cellLe (x y : Cell) :
    statCellLe x y = Storage.cellLe x y := rfl

theorem zoneSummaryOfColZoneMap_valid {col : Nat} {zm : ColZoneMap} {rows : Table}
    (hv : zm.Valid col rows) :
    (zoneSummaryOfColZoneMap zm).Valid col rows := by
  intro r hr
  have h := hv r hr
  dsimp only [zoneSummaryOfColZoneMap] at h ⊢
  exact h

theorem fragmentDataOfSegment_valid {seg : Segment} (hv : seg.Valid) :
    (fragmentDataOfSegment seg).Valid := by
  intro col zm hmem
  rcases List.mem_map.mp hmem with ⟨⟨c, z⟩, hcz, heq⟩
  simp only [Prod.mk.injEq] at heq
  rcases heq with ⟨rfl, rfl⟩
  exact zoneSummaryOfColZoneMap_valid (hv (c, z) hcz)

/-- Build a `Cost.Subdivision` directly from a `Storage.Segment`. -/
def subdivisionOfSegment (id : Nat) (source : String) (seg : Segment)
    (pruned : Bool := false) : Subdivision :=
  Subdivision.fromSegment id source (fragmentDataOfSegment seg) pruned

/-! ## Iceberg Table & Catalog Configuration -/

/-- Full Iceberg table definition combining format metadata with optional physical
`Storage.Segment` backing. -/
structure IcebergTable where
  meta : FormatTableMeta
  deriving Repr, DecidableEq

/-- Construct a `FormatFragmentMeta` directly from a `Storage.Segment`. -/
def FormatFragmentMeta.ofSegment (id : String) (seg : Segment)
    (partitionKey : Option String := none)
    (epoch : Nat := 0)
    (layout : Option String := none)
    (capacity : Option Nat := none)
    (encodedColBytes : Option (List Nat) := none)
    (worker : Option String := none) : FormatFragmentMeta :=
  { id := id
    partitionKey := partitionKey
    data := fragmentDataOfSegment seg
    epoch := epoch
    layout := layout
    capacity := capacity
    encodedColBytes := encodedColBytes
    worker := worker }

/-- Catalog of Iceberg tables driving `StatsProvider`, `Cost.Subdivision`, and `Optimizer`. -/
structure IcebergCatalog where
  tables : List IcebergTable := []
  useEncodedWidths : Bool := true
  defaultSelectivityBp : Nat := 5000
  deriving Repr, DecidableEq

def IcebergCatalog.find? (cat : IcebergCatalog) (name : String) : Option IcebergTable :=
  cat.tables.find? (·.meta.name == name)

/-- Project an `IcebergCatalog` into a unified `StatsProvider` with hierarchical fragment
profiles, encoded/decoded column widths, zone-map access summaries, and uncertainty bounds. -/
def IcebergCatalog.toStatsProvider (cat : IcebergCatalog) : StatsProvider :=
  StatsProvider.ofFormatTables (cat.tables.map (·.meta))
    cat.useEncodedWidths cat.defaultSelectivityBp

/-- Build a certified `DAG.Registry` extending `DAG.standardRegistry` with Iceberg-oriented
distribution-aware, version-aware CSE, and visibility pushdown rules.
Does NOT mutate `DAG.standardRegistry`. -/
def icebergRegistry : Registry :=
  let baseIds := DAG.standardRegistry.rules.map (·.id)
  let candidates : List Rule :=
    distributionAwareRules ++
    [ .ofExpansion
        ⟨"storage.version-aware-cse", "storage", [.explore], 55, fun _ => true⟩
        Rules.Storage.VersionedIncremental.versionAwareCSERule
    , .ofExpansion
        ⟨"storage.visibility-pushdown", "storage", [.explore], 56, fun _ => true⟩
        Rules.Storage.VersionedIncremental.visibilityPushdownRule
    ]
  let dedupNew := candidates.foldl (fun acc r =>
    if (baseIds ++ acc.map (·.id)).contains r.id then acc else acc ++ [r]) []
  (Registry.create (DAG.standardRegistry.rules ++ dedupNew)).getD DAG.standardRegistry

/-- Configure a standard `SummonDB.Optimizer` from an `IcebergCatalog`.
Uses `defaultSource` when specified so predicate selectivities use `sp.selectivityBp`. -/
def IcebergCatalog.toOptimizer (cat : IcebergCatalog)
    (defaultSource : Option String := none)
    (weights : Weights := {})
    (prices : ResourceWeights := .legacy)
    (sizing : RowSizing := {})
    (registry : Registry := DAG.standardRegistry)
    (updates : Option UpdateWorkload := none)
    (feedback : Option FeedbackSnapshot := none) : Optimizer :=
  let sp := cat.toStatsProvider
  { stats := sp.toStats defaultSource
    weights := weights
    prices := prices
    sizing := sizing
    registry := registry
    updates := updates
    feedback := feedback }

/-- Build a `Cost.Subdivision` list for a table in `cat` evaluated against predicate `p`. -/
def IcebergCatalog.subdivisionsFor (cat : IcebergCatalog) (tableName : String) (p : Pred) :
    List Subdivision :=
  match cat.find? tableName with
  | none => []
  | some tbl =>
    tbl.meta.fragments.zipIdx.map fun (f, idx) =>
      let pruned : Bool := decideFragment f.data p == .skip
      Subdivision.fromSegment idx tableName f.data pruned

end SummonDB.Optimizer.Iceberg
