import SummonDB.Adapters.Iceberg.Conversion

namespace SummonDB.Adapters.Iceberg

open SummonDB
open SummonDB.Statistics
open SummonDB.Storage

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

end SummonDB.Adapters.Iceberg
