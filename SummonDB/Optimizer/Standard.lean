import SummonDB.Optimizer.Core
import SummonDB.Catalog.Standard

namespace SummonDB

/-- Build the standard statistics-aware rule registry for `stats`. -/
def Optimizer.registryFor (stats : Stats) : DAG.Registry :=
  Catalog.standard stats

/-- Build the standard optimizer with the complete rule catalog and statistics-aware join ordering. -/
def Optimizer.standard (stats : Stats)
    (weights : Weights := {})
    (prices : Cost.ResourceWeights := .execution)
    (sizing : Cost.RowSizing := {})
    (updates : Option UpdateWorkload := none)
    (feedback : Option Cost.FeedbackSnapshot := none) : Optimizer :=
  { stats
    registry := Catalog.standard stats
    weights
    prices
    sizing
    updates
    feedback }

end SummonDB
