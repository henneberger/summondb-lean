import SummonDB.Optimizer.Standard
import SummonDB.Adapters.Iceberg.Catalog
import SummonDB.Adapters.Iceberg.Rules
import SummonDB.Adapters.Iceberg.Subdivision

namespace SummonDB.Adapters.Iceberg

open SummonDB
open SummonDB.DAG
open SummonDB.Cost

/-- Configure the standard `SummonDB.Optimizer` from an `IcebergCatalog`.
Uses `defaultSource` when specified so predicate selectivities use `sp.selectivityBp`,
and defaults to the standard catalog with multi-root sharing unless a custom `registry` is supplied. -/
def IcebergCatalog.toOptimizer (cat : IcebergCatalog)
    (defaultSource : Option String := none)
    (weights : Weights := {})
    (prices : ResourceWeights := .execution)
    (sizing : RowSizing := {})
    (registry : Option Registry := none)
    (updates : Option UpdateWorkload := none)
    (feedback : Option FeedbackSnapshot := none) : Optimizer :=
  let sp := cat.toStatsProvider
  let st := sp.toStats defaultSource
  { stats := st
    registry := registry.getD ((Catalog.standard st).extendDedup Optimizer.workloadRules)
    weights
    prices
    sizing
    updates
    feedback }

end SummonDB.Adapters.Iceberg
