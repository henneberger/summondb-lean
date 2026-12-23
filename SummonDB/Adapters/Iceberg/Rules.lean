import SummonDB.Catalog.Standard
import SummonDB.Optimizer.DistributionAware
import SummonDB.Optimizer.VersionedIncremental
import SummonDB.Optimizer.Workload

namespace SummonDB.Adapters.Iceberg

open SummonDB
open SummonDB.DAG

/-- Iceberg-oriented distribution-aware, version-aware CSE, and visibility pushdown rules. -/
def icebergRules : List Rule :=
  distributionAwareRules ++ Optimizer.workloadRules ++
  [ .ofExpansion
      ⟨"storage.version-aware-cse", "storage", [.explore], 55, fun _ => true⟩
      Rules.Storage.VersionedIncremental.versionAwareCSERule
  , .ofExpansion
      ⟨"storage.visibility-pushdown", "storage", [.explore], 56, fun _ => true⟩
      Rules.Storage.VersionedIncremental.visibilityPushdownRule
  ]

/-- Build a certified `DAG.Registry` extending `base` with Iceberg-oriented rules. -/
def icebergRegistryWith (base : Registry) : Registry :=
  base.extendDedup icebergRules

/-- Build a certified Iceberg `DAG.Registry` extending `Catalog.standard stats`. -/
def icebergRegistry (stats : Stats := { rows := fun _ => 0 }) : Registry :=
  icebergRegistryWith (Catalog.standard stats)

end SummonDB.Adapters.Iceberg
