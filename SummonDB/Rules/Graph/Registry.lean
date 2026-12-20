import SummonDB.Rules.Graph.Frontier
import SummonDB.Rules.Graph.Traversal
import SummonDB.Rules.Graph.CountLimit
import SummonDB.Rules.Graph.Optional
import SummonDB.Rules.Graph.EdgeBind
import SummonDB.Rewrite.Registry.Core
import SummonDB.DAG.References
import SummonDB.Rules.Graph.Reachability
import SummonDB.Rules.Graph.Pruning
import SummonDB.Rules.Graph.BoundedReuse
import SummonDB.Rules.Graph.Anchor
import SummonDB.Rules.Graph.Patterns
import SummonDB.Rules.Graph.Planning
import SummonDB.Rules.Graph.Sparse
import SummonDB.Rules.Graph.State
import SummonDB.Rules.Graph.Boundary
import SummonDB.Rules.Graph.Postings

namespace SummonDB.Rules.Graph
open SummonDB.DAG

/-- Only fuse a private intermediate closure. A shared result is an opportunity
for BFS reuse, and folding it back would undo that choice in every HEP round. -/
private def privateClosure : Rule where
  id := "rec.semi-naive"
  family := "recursion"
  phases := [.explore]
  priority := 42
  accepts := fun | .repeatUnion s .. => !s.all | _ => false
  generate p := p.dag.graph.zipIdx.filterMap fun (n, idx) =>
    match n with
    | .repeatUnion s seed _ =>
      if !s.all && p.dag.refCount (idx+1+seed) == 1 then
        Alternative.fromPass p (Traversal.semiNaive.toPass "rec.semi-naive"
          (some (p.dag.graph.length - (idx+1))))
      else none
    | _ => none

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
     BoundedReuse.distinctEdgesRule,
   .ofExpansion ⟨"rec.reach", "recursion", [.explore], 40,
     fun | .join .semi .. | .join .anti .. => true | _ => false⟩ Traversal.reach,
   .ofExpansion ⟨"rec.distinct", "recursion", [.explore], 41,
     fun | .repeatUnion s .. => !s.all | _ => false⟩ Traversal.distinctSeed,
   privateClosure,
   .ofExpansion ⟨"graph.varlength-prune", "graph", [.explore], 43,
     fun | .union false .. => true | _ => false⟩ Traversal.pruneUnion,
   .ofExpansion ⟨"graph.cypher-to-sql", "graph", [.explore], 44,
     fun | .repeatUnion s .. => s.all && s.limit == 2 | _ => false⟩ Traversal.lowerTwo,
   .ofExpansion ⟨"graph.qpp-to-varexpand", "graph", [.explore], 45,
     fun | .union false .. => true | _ => false⟩ Patterns.quantified,
   .ofExpansion ⟨"graph.expand-into", "graph", [.explore], 46,
     fun | .project .. => true | _ => false⟩ Patterns.expandInto,
   .ofExpansion ⟨"graph.optional-elim", "graph", [.explore], 47,
     fun | .project .. => true | _ => false⟩ Patterns.optionalElim,
   .ofExpansion ⟨"graph.cartesian-to-join", "graph", [.explore], 48,
     fun | .calc (.eq (.col _) (.col _)) .. => true | _ => false⟩ Patterns.cartesian,
   .ofExpansion ⟨"graph.expand-order", "graph", [.explore], 49,
     fun | .join .semi .. => true | _ => false⟩ Patterns.expandOrder,
   .ofExpansion ⟨"graph.id-seek", "graph", [.explore], 50,
     fun | .filter (.eq (.col 0) (.lit _)) _ => true | _ => false⟩ Postings.idSeek,
   .ofExpansion ⟨"graph.anchor", "graph", [.explore], 51,
     fun | .filter (.and ..) _ => true | _ => false⟩ Postings.anchor,
   .ofExpansion ⟨"graph.or-leaf", "graph", [.explore], 52,
     fun | .filter (.or ..) _ => true | _ => false⟩ (Postings.unionSeek false),
   .ofExpansion ⟨"graph.multi-label-scan", "graph", [.explore], 53,
     fun | .filter (.or ..) _ => true | _ => false⟩ (Postings.unionSeek true),
   .ofExpansion ⟨"graph.count-store", "graph", [.explore], 54,
     fun | .aggregate agg _ => isGlobalUnfilteredCount agg | _ => false⟩ Postings.countStore,
   .ofExpansion ⟨"graph.cartesian-index-seek", "graph", [.explore], 55,
     fun | .filter (.eq (.col 0) (.col 1)) _ => true | _ => false⟩ Postings.cartesianSeek,
   .ofExpansion ⟨"graph.degree-lookup", "graph", [.explore], 56,
     fun | .aggregate agg _ => isGlobalUnfilteredCount agg | _ => false⟩ Postings.degree,
   .ofExpansion ⟨"rec.magic-sets", "recursion", [.explore], 57,
     fun | .join .semi (.eq (.col _) (.col _)) .. => true | _ => false⟩ Boundary.magicSets,
   .ofExpansion ⟨"rec.schema-shape-reduce", "recursion", [.explore], 58,
     fun | .repeatUnion s .. => 1 < s.limit | _ => false⟩ Boundary.schemaReduce,
   .ofExpansion ⟨"graph.qpp-boundary-predicates", "graph", [.explore], 59,
     fun | .calc .. => true | _ => false⟩ Boundary.copyBoundary,
   State.elideRule, State.lateRule,
   .ofExpansion ⟨"rec.invariant-build-side", "recursion", [.explore], 62,
     fun | .repeatUnion .. => true | _ => false⟩ Frontier.invariantBuild,
   .ofExpansion ⟨"rec.using-key", "recursion", [.explore], 63,
     fun | .aggregate .. => true | _ => false⟩ Frontier.usingKey,
   .ofExpansion ⟨"rec.key-state-join", "recursion", [.explore], 64,
     fun | .join .inner .. => true | _ => false⟩ Frontier.stateJoin,
   .ofExpansion ⟨"rec.direction", "recursion", [.explore], 65,
     fun | .join .semi .. => true | _ => false⟩ Frontier.direction,
   .ofExpansion ⟨"rec.ordered-queue", "recursion", [.explore], 66,
     fun | .sort _ 0 (some _) _ => true | _ => false⟩ Frontier.orderedQueue,
   .ofExpansion ⟨"graph.shortest-path", "graph", [.explore], 67,
     fun | .aggregate .. => true | _ => false⟩ Frontier.shortest,
   .ofExpansion ⟨"graph.selective-path-nfa", "graph", [.explore], 68,
     fun | .repeatUnion .. => true | _ => false⟩ Frontier.selectiveNfa,
   .ofExpansion ⟨"graph.anonymous-chain-fuse", "graph", [.explore], 69,
     fun | .project [.col 0, .col 3] _ => true | _ => false⟩ Sparse.anonymous,
   .ofExpansion ⟨"graph.matrix-traverse", "graph", [.explore], 70,
     fun | .project [.col 0, .col 3] _ => true | _ => false⟩ Sparse.reassociate,
   .ofExpansion ⟨"graph.delta-mxm", "graph", [.explore], 71,
     fun | .project [.col 0, .col 3] _ => true | _ => false⟩ Sparse.deltaProduct,
   .ofExpansion ⟨"graph.triadic", "graph", [.explore], 72,
     fun | .join .semi .. | .join .anti .. => true | _ => false⟩ Sparse.triangle,
   .ofExpansion ⟨"graph.undirected-union", "graph", [.explore], 73,
     fun | .repeatUnion .. => true | _ => false⟩ Sparse.undirected,
   .ofExpansion ⟨"graph.split-trail", "graph", [.explore], 74,
     fun | .repeatUnion .. => true | _ => false⟩ Sparse.splitTrail,
   .ofExpansion ⟨"graph.rel-uniqueness", "graph", [.explore], 75,
     fun | .join .inner (.and ..) .. => true | _ => false⟩ Sparse.uniqueRel,
   .ofExpansion ⟨"graph.into-vs-all-heuristic", "graph", [.explore], 76,
     fun | .project [.col 0, .col 1] _ => true | _ => false⟩ Sparse.chooseInto,
   .ofExpansion ⟨"graph.ordered", "graph", [.explore], 77,
     fun | .sort .. => true | _ => false⟩ Sparse.ordered,
   .ofExpansion ⟨"graph.shortest-fixed-length", "graph", [.explore], 78,
     fun | .aggregate .. => true | _ => false⟩ Sparse.shortestFixed,
   .ofExpansion ⟨"graph.collect-distinct", "graph", [.explore], 79,
     fun | .union false .. => true | _ => false⟩ Sparse.distinctCollection,
   .ofExpansion ⟨"graph.label-infer", "graph", [.explore], 80,
     fun | .join .inner .. => true | _ => false⟩ Planning.labelInfer,
   .ofExpansion ⟨"graph.label-scan-join", "graph", [.explore], 81,
     fun | .correlate .semi .. => true | _ => false⟩ Planning.labelScan,
   .ofExpansion ⟨"graph.varlen-anchor-promotion", "graph", [.explore], 82,
     fun | .join .semi .. => true | _ => false⟩ Planning.promote,
   .ofExpansion ⟨"graph.eager", "graph", [.explore], 83,
     fun | .tableModify .. => true | _ => false⟩ Planning.skipBarrier,
   .ofExpansion ⟨"graph.merge-specialize", "graph", [.explore], 84,
     fun | .tableModify _ .insert _ => true | _ => false⟩ Planning.mergeOne,
   .ofExpansion ⟨"graph.tx-batching", "graph", [.explore], 85,
     fun | .union true .. => true | _ => false⟩ Planning.batchInsert]

private theorem graphIdsUnique : (graphRules.map (·.id)).Nodup := by
  decide +kernel

private theorem graphRulesNamed :
    graphRules.all (fun r => r.id != "" && r.family != "" && !r.phases.isEmpty) = true := by
  decide +kernel

/-- Standalone certified registry for the graph specialization fragment. -/
def graphRegistry : Registry where
  rules := graphRules
  unique := graphIdsUnique
  named := by simpa [List.all_eq_true, and_assoc] using graphRulesNamed

theorem graphRules_ids_nodup : (graphRules.map (·.id)).Nodup :=
  graphRegistry.unique

theorem graphRules_disjoint_recursion_ids :
    graphRules.all (fun r => r.id != "recursive.zero" && r.id != "recursive.impossible") = true := by
  decide +kernel

def graphFamily : List Rule :=
  graphRules ++ [CountLimitTopicRule, OptionalTopicRule, EdgeBindTopicRule]

end SummonDB.Rules.Graph
