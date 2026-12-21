import SummonDB.Cost.Pricing
import SummonDB.Rewrite.Registry.Core

namespace SummonDB

structure UpdateWorkload where
  batches : Nat
  /-- Expected signed changes per join input per batch. -/
  changes : Nat

/-- Optimizer kernel configuration. Explicit `registry` keeps the kernel
    decoupled from the full rule catalog and execution backends. -/
structure Optimizer where
  stats : Stats
  registry : DAG.Registry
  weights : Weights := {}
  prices : Cost.ResourceWeights := .execution
  sizing : Cost.RowSizing := {}
  updates : Option UpdateWorkload := none
  feedback : Option Cost.FeedbackSnapshot := none

end SummonDB
