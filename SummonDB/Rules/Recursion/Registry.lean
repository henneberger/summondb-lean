import SummonDB.Rewrite.Registry.Core
import SummonDB.Rules.Graph.Reachability
import SummonDB.Rules.Recursion.ZeroLimit

namespace SummonDB.DAG

def recursionRules : List Rule :=
  [.ofExpansion ⟨"recursive.zero", "recursion", cleanupPhases, 30,
     fun | .repeatUnion spec .. => spec.limit == 0 | _ => false⟩ zeroLimitRule,
   .ofExpansion ⟨"recursive.impossible", "graph", cleanupPhases, 31,
     fun | .repeatUnion spec .. => spec.limit != 0 | _ => false⟩
     Rules.Graph.Reachability.impossibleEdgeRule]

end SummonDB.DAG
