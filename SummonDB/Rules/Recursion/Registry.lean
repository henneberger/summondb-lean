import SummonDB.Rules.Recursion.Cycle
import SummonDB.Rewrite.Registry.Core
import SummonDB.Rules.Graph.Reachability
import SummonDB.Rules.Recursion.ZeroLimit
import SummonDB.Rules.Recursion.Simplify

namespace SummonDB.DAG

def recursionRules : List Rule :=
  [.ofExpansion ⟨"recursive.zero", "recursion", cleanupPhases, 30,
     fun | .repeatUnion spec .. => spec.limit == 0 | _ => false⟩ zeroLimitRule,
   .ofExpansion ⟨"recursive.impossible", "graph", cleanupPhases, 31,
     fun | .repeatUnion spec .. => spec.limit != 0 | _ => false⟩
     Rules.Graph.Reachability.impossibleEdgeRule]

/-- Extended certified recursion rules for Coordinator 00 integration. -/
def recursionExtendedRules : List Rule :=
  [.ofExpansion ⟨"recursive.empty-seed", "recursion", cleanupPhases, 29,
     fun | .repeatUnion spec .. => spec.limit != 0 | _ => false⟩ Rules.Recursion.emptySeedRule,
   .ofExpansion ⟨"recursive.unroll-one", "recursion", [.explore], 32,
     fun | .repeatUnion spec .. => spec.limit == 1 | _ => false⟩ Rules.Recursion.unrollOneRule,
   .ofExpansion ⟨"recursive.pred-pushdown", "recursion", [.normalize, .explore], 33,
     fun | .filter .. => true | _ => false⟩ Rules.Recursion.predPushdownRule]

def recursionFamily : List Rule :=
  recursionRules ++ recursionExtendedRules ++ [CycleTopicRule]

end SummonDB.DAG
