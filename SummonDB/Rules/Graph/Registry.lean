import SummonDB.Rewrite.Registry.Core
import SummonDB.Rules.Graph.Reachability
import SummonDB.Rules.Graph.Pruning
import SummonDB.Rules.Graph.BoundedReuse
import SummonDB.Rules.Graph.Anchor

namespace SummonDB.Rules.Graph
open SummonDB.DAG

/-- Graph specialization registry fragment for Owner 00 integration.
Disjoint from Owner 11's `recursionRules` (`recursive.zero`, `recursive.impossible`) so it can
be appended directly to `standardRules` without ID collisions. -/
def graphRules : List Rule :=
  [.ofExpansion ⟨"graph.empty-seed", "graph", cleanupPhases, 32,
     fun | .repeatUnion spec .. => spec.limit != 0 | _ => false⟩
     Pruning.emptySeedRule,
   .ofExpansion ⟨"graph.transition-prune", "graph", [.normalize, .explore], 33,
     fun | .repeatUnion spec .. => spec.limit != 0 | _ => false⟩
     Pruning.transitionPruneRule,
   .ofExpansion ⟨"graph.seed-prune", "graph", [.normalize, .explore], 34,
     fun | .filter .. => true | _ => false⟩
     Pruning.seedPruneRule,
   .ofExpansion ⟨"graph.anchor-edge-specialize", "graph", [.explore], 35,
     fun | .repeatUnion spec .. => spec.limit == 1 | _ => false⟩
     Anchor.anchorEdgeSpecializeRule,
   .ofExpansion ⟨"graph.unroll-one", "graph", [.explore], 36,
     fun | .repeatUnion spec .. => spec.limit == 1 | _ => false⟩
     BoundedReuse.unrollOneRule,
   .ofExpansion ⟨"graph.bfs-depth-reuse", "graph", [.explore], 37,
     fun | .repeatUnion spec .. => !spec.all && decide (2 ≤ spec.limit) | _ => false⟩
     BoundedReuse.bfsDepthReuseRule,
   .ofExpansion ⟨"graph.redundant-label-check", "graph", cleanupPhases, 38,
     fun | .filter .. => true | _ => false⟩
     Anchor.redundantLabelCheckRule]

/-- Standalone certified registry for the graph specialization fragment. -/
def graphRegistry : Registry :=
  (Registry.create graphRules).get (by decide)

theorem graphRules_ids_nodup : (graphRules.map (·.id)).Nodup :=
  graphRegistry.unique

theorem graphRules_disjoint_recursion_ids :
    graphRules.all (fun r => r.id != "recursive.zero" && r.id != "recursive.impossible") = true := by
  decide

end SummonDB.Rules.Graph
