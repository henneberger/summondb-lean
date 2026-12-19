import SummonDB.Rewrite.Registry.Core
import SummonDB.Rules.Aggregate.Reduce

namespace SummonDB.DAG

def aggregateRules : List Rule :=
  [.ofExpansion ⟨"aggregate.reduce", "aggregate", cleanupPhases, 25,
     fun | .aggregate spec _ => spec.isGlobal | _ => false⟩ aggregateReduceRule]

end SummonDB.DAG
