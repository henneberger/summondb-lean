import SummonDB.Rewrite.Registry.Core
import SummonDB.Rules.Graph.Reachability
import SummonDB.Rules.Graph.Pruning
import SummonDB.Rules.Graph.BoundedReuse
import SummonDB.Rules.Graph.Anchor

namespace SummonDB.Rules.Graph
open SummonDB.DAG

def graphRules : List Rule :=
  [.ofExpansion ⟨"graph.transition-prune", "graph", [.normalize, .explore], 33,
     fun | .repeatUnion spec .. => spec.limit != 0 | _ => false⟩
     Pruning.transitionPruneRule,
   .ofExpansion ⟨"graph.seed-prune", "graph", [.normalize, .explore], 34,
     fun | .filter .. => true | _ => false⟩
     Pruning.seedPruneRule,
   .ofExpansion ⟨"graph.anchor-edge-specialize", "graph", [.explore], 35,
     fun | .repeatUnion spec .. => spec.limit == 1 | _ => false⟩
     Anchor.anchorEdgeSpecializeRule,
   .ofExpansion ⟨"graph.bfs-depth-reuse", "graph", [.explore], 37,
     fun | .repeatUnion spec .. => !spec.all && decide (2 ≤ spec.limit) | _ => false⟩
     BoundedReuse.bfsDepthReuseRule,
   .ofExpansion ⟨"graph.redundant-label-check", "graph", cleanupPhases, 38,
     fun | .filter .. => true | _ => false⟩
     Anchor.redundantLabelCheckRule,
   .ofExpansion ⟨"graph.edge-multiplicity-collapse", "graph", cleanupPhases, 39,
     fun | .repeatUnion spec .. => !spec.all | _ => false⟩
     BoundedReuse.distinctEdgesRule]

/-- Standalone certified registry for the graph specialization fragment. -/
def graphRegistry : Registry :=
  (Registry.create graphRules).get (by decide)

theorem graphRules_ids_nodup : (graphRules.map (·.id)).Nodup :=
  graphRegistry.unique

theorem graphRules_disjoint_recursion_ids :
    graphRules.all (fun r => r.id != "recursive.zero" && r.id != "recursive.impossible") = true := by
  decide

end SummonDB.Rules.Graph
