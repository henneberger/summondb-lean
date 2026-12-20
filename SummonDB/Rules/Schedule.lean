import SummonDB.Rewrite.Scheduling.HEP
import SummonDB.Rules.Predicate.Registry
import SummonDB.Rules.Aggregate.Registry
import SummonDB.Rules.Join.Registry
import SummonDB.Rules.Sort.Registry
import SummonDB.Rules.Recursion.Registry
import SummonDB.Rules.Materialization.Registry
import SummonDB.Rules.SetOperation.Registry
import SummonDB.Rules.Projection.Registry
import SummonDB.Rules.Access.Registry
import SummonDB.Rules.Decorrelation.Registry
import SummonDB.Rules.Window.Registry
import SummonDB.Rules.Physical.Registry
import SummonDB.Rules.Graph.Registry
import SummonDB.Rules.Storage.Registry
import SummonDB.Rules.Stream.Registry

namespace SummonDB.DAG

def standardRules : List Rule :=
  [predicateFamily, aggregateFamily, joinFamily, sortFamily,
   recursionFamily, materializationFamily, setOperationFamily, projectionFamily,
   accessFamily, Rules.Decorrelation.decorrelationFamily, windowFamily, physicalFamily,
   Rules.Graph.graphFamily, storageFamily, streamFamily].flatten

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def standardRegistry : Registry :=
  (Registry.create standardRules).get (by decide)

end SummonDB.DAG
