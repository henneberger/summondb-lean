import SummonDB.Statistics.FormatStats
import SummonDB.Cost.Subdivision
import SummonDB.Storage.Pruning.Segments
import SummonDB.Stream.Updates.Delta

namespace SummonDB.Adapters.Iceberg

open SummonDB
open SummonDB.Statistics
open SummonDB.Cost
open SummonDB.Storage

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

end SummonDB.Adapters.Iceberg
