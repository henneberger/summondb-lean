import SummonDB.Adapters.Iceberg

/-! Compatibility re-export of `SummonDB.Adapters.Iceberg` under `SummonDB.Optimizer.Iceberg`. -/
namespace SummonDB.Optimizer.Iceberg
export SummonDB.Adapters.Iceberg (
  zoneSummaryOfColZoneMap fragmentDataOfSegment statDeltaOfStreamDelta
  statCellLe_eq_storage_cellLe zoneSummaryOfColZoneMap_valid fragmentDataOfSegment_valid
  subdivisionOfSegment IcebergTable IcebergCatalog icebergRules
  icebergRegistryWith icebergRegistry
)
end SummonDB.Optimizer.Iceberg
