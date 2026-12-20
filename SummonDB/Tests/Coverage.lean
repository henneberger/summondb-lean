import SummonDB.Tests.Coverage.ConstFold
import SummonDB.Tests.Coverage.BoolSimplify
import SummonDB.Tests.Coverage.Projection
import SummonDB.Tests.Coverage.JoinPrune
import SummonDB.Tests.Coverage.Delta
import SummonDB.Tests.Coverage.Joins
import SummonDB.Tests.Coverage.Feedback
import SummonDB.Tests.Coverage.Streams
import SummonDB.Tests.Coverage.Storage
import SummonDB.Tests.Coverage.Planning
import SummonDB.Tests.Coverage.Rules
import SummonDB.Verification.Schedule
import SummonDB.Tests.Driver
import SummonDB.Tests.Physical.Acceptance
import SummonDB.Tests.Metadata.Acceptance
import SummonDB.Tests.Statistics.Acceptance
import SummonDB.Tests.Rules.Join.Acceptance
import SummonDB.Verification.Coverage
import SummonDB.Tests.CheckedSearch
import SummonDB.Tests.Fixtures
import SummonDB.Tests.Coverage.Rules.AccessPrewherePushdown
import SummonDB.Tests.Coverage.Rules.AggTwoPhase
import SummonDB.Tests.Coverage.Rules.ColAggTableElim
import SummonDB.Tests.Coverage.Rules.ColAndRestrictionPushdown
import SummonDB.Tests.Coverage.Rules.ColBitmapIndex
import SummonDB.Tests.Coverage.Rules.ColCandidateListAlgebra
import SummonDB.Tests.Coverage.Rules.ColDeleteVectorPush
import SummonDB.Tests.Coverage.Rules.ColDictFilter
import SummonDB.Tests.Coverage.Rules.ColGlobalDict
import SummonDB.Tests.Coverage.Rules.ColIndexOrDocvaluesChoice
import SummonDB.Tests.Coverage.Rules.ColOrderIndex
import SummonDB.Tests.Coverage.Rules.ColPartFilterMissCache
import SummonDB.Tests.Coverage.Rules.ColPrewhereStage
import SummonDB.Tests.Coverage.Rules.ColRleExec
import SummonDB.Tests.Coverage.Rules.ColSubcolumnPrune
import SummonDB.Tests.Coverage.Rules.ColTermDictFacetPushdown
import SummonDB.Tests.Coverage.Rules.CostDopFeedback
import SummonDB.Tests.Coverage.Rules.CostFeedback
import SummonDB.Tests.Coverage.Rules.CostMemoryGrantFeedback
import SummonDB.Tests.Coverage.Rules.CostSecondaryStats
import SummonDB.Tests.Coverage.Rules.CostSupportFunctions
import SummonDB.Tests.Coverage.Rules.ExprArithSimplify
import SummonDB.Tests.Coverage.Rules.ExprDecimalReduce
import SummonDB.Tests.Coverage.Rules.ExprDistinctFromSimplify
import SummonDB.Tests.Coverage.Rules.ExprIsBoolSimplify
import SummonDB.Tests.Coverage.Rules.ExprParamFold
import SummonDB.Tests.Coverage.Rules.ExprRedundantPred
import SummonDB.Tests.Coverage.Rules.GraphAnchor
import SummonDB.Tests.Coverage.Rules.GraphOptionalElim
import SummonDB.Tests.Coverage.Rules.GraphOrdered
import SummonDB.Tests.Coverage.Rules.GraphPathMatElide
import SummonDB.Tests.Coverage.Rules.GraphQppBoundaryPredicates
import SummonDB.Tests.Coverage.Rules.GraphQppToVarexpand
import SummonDB.Tests.Coverage.Rules.GraphTriadic
import SummonDB.Tests.Coverage.Rules.JoinFullToLeft
import SummonDB.Tests.Coverage.Rules.MatPartial
import SummonDB.Tests.Coverage.Rules.MergeSetopFlatten
import SummonDB.Tests.Coverage.Rules.MergeView
import SummonDB.Tests.Coverage.Rules.OrderBushy
import SummonDB.Tests.Coverage.Rules.OrderGenetic
import SummonDB.Tests.Coverage.Rules.OrderGreedy
import SummonDB.Tests.Coverage.Rules.PhysShuffleUnionPushdown
import SummonDB.Tests.Coverage.Rules.PredHavingGroupingSets
import SummonDB.Tests.Coverage.Rules.PredJoinDerive
import SummonDB.Tests.Coverage.Rules.PredOrExpansion
import SummonDB.Tests.Coverage.Rules.PredPullup
import SummonDB.Tests.Coverage.Rules.PredPushdownAgg
import SummonDB.Tests.Coverage.Rules.PredPushdownSetop
import SummonDB.Tests.Coverage.Rules.PredPushdownWindow
import SummonDB.Tests.Coverage.Rules.ProjExprPushdown
import SummonDB.Tests.Coverage.Rules.RecOrderedQueue
import SummonDB.Tests.Coverage.Rules.RecUsingKey
import SummonDB.Tests.Coverage.Rules.SetopAggPushdown
import SummonDB.Tests.Coverage.Rules.SetopJoinDistribute
import SummonDB.Tests.Coverage.Rules.SetopMerge
import SummonDB.Tests.Coverage.Rules.SortKeyReduce
import SummonDB.Tests.Coverage.Rules.SortSplitSpanUnion
import SummonDB.Tests.Coverage.Rules.StreamDistinctOnDedup
import SummonDB.Tests.Coverage.Rules.StreamIncremental
import SummonDB.Tests.Coverage.Rules.StreamIntervalJoinConvert
import SummonDB.Tests.Coverage.Rules.StreamMonotonicAggCollapse
import SummonDB.Tests.Coverage.Rules.StreamSkewSaltedDistinct
import SummonDB.Tests.Coverage.Rules.StreamSkewSaltedJoin
import SummonDB.Tests.Coverage.Rules.SubqMagicDecorrelate
import SummonDB.Tests.Coverage.Rules.SubqSjMaterialization
import SummonDB.Tests.Coverage.Rules.SubqUncorrelatedOnce
import SummonDB.Tests.Coverage.Rules.WinFrameOptimize
import SummonDB.Tests.Coverage.Rules.WinToAgg

namespace SummonDB.Tests
open Verification DAG

theorem projectRegression : step pushDown q = pushed := by decide

private def opt : Optimizer :=
  { stats := {rows := fun _ => 100, selectivity := fun _ => 1000}, registry := fixtureRegistry [pushDown] (by decide) }

#guard singletonPlan opt (fun _ => some [.number]) q == some pushed
#guard singletonPlan opt (fun _ => some [.number]) q (some 1) == some pushed

theorem projectionSound (db : DB) (g : Graph) :
    eval db (step pushDown g) = eval db g := step_sound _ _ _

theorem exactRegression (q : OptimizationRequest) (r : OptimizationResult opt q)
    (h : q.strategy = .exact) (y : Optimizer.Candidate opt q r.input)
    (hy : DP.Reaches (Optimizer.Candidate.steps opt q r.input)
      (Optimizer.Candidate.initial opt q r.input) y) :
    r.cost ≤ opt.objective y.logical.output.dag y.policy :=
  r.exact_minimum h y hy

theorem compositeRegression :
    Statistics.compositeNDV [[1,1],[1,1],[2,2],[.null,2]] [0,1] = 2 := by decide

private def evidence : List Evidence :=
  [Coverage.Projection.evidence,
   Coverage.JoinPrune.evidence,
   Coverage.BoolSimplify.evidence,
   Coverage.ConstFold.evidence,
   ⟨"cost.metadata", ``cardProperty, ``cardBounds_sound, ``Statistics.rowBoundProperty,
    ``Metadata.Acceptance.diamondOneEmptyInner_always_empty,
    "Certified cardinality transfers under declared source bounds"⟩,
   ⟨"cost.histograms", ``Statistics.buildEquiDepth, ``Statistics.buildEquiDepth_represents,
    ``Statistics.collectColumnDistribution, ``Distributions.rangeRegression,
    "Numeric equi-depth buckets with a positive bucket budget"⟩,
   ⟨"cost.extended-stats", ``Statistics.compositeNDV, ``Statistics.compositeNDV_pair_le_prod,
    ``Statistics.collectCompositeDistribution, ``compositeRegression,
    "Non-NULL tuple frequencies and exact joint NDV"⟩,
   ⟨"cost.plan-choice", ``DP.choose, ``DP.choose_optimal, ``Optimizer.optimize, ``exactRegression,
    "Minimum modeled price over scheduled pass subsequences"⟩,
   ⟨"phys.join-algo", ``SummonDB.Physical.extend, ``SummonDB.Physical.policyPath_complete,
    ``SummonDB.Execution.runNode, ``Physical.Acceptance.dup_exact_refinement,
    "Inner join selection among nested loop, hash and verified index lookup"⟩,
   ⟨"rec.unroll", ``SummonDB.Rules.Recursion.unrollOneRule,
    ``SummonDB.Rules.Recursion.unrollOne_equivalent, ``standardRegistry,
    ``SummonDB.Tests.Graph.Independent.unroll_one_all_db, "One transition over a shared seed"⟩,
   ⟨"rec.pred-pushdown", ``SummonDB.Rules.Recursion.predPushdownRule,
    ``SummonDB.Rules.Recursion.predPushdown_equivalent, ``standardRegistry,
    ``SummonDB.Tests.Rules.Reuse.Acceptance.tenantRecFiltered_sound,
    "Move an invariant tenant restriction to the recursive seed"⟩,
   ⟨"graph.filter-into-expand", ``SummonDB.Rules.Graph.Pruning.seedPruneRule,
    ``SummonDB.Rules.Graph.Pruning.filter_iteration_run_seed_prune, ``standardRegistry,
    ``SummonDB.Tests.Graph.Independent.seed_prune_all_db,
    "Seed pruning when the transition requires the output predicate"⟩,
   ⟨"graph.bfs-depth-reuse", ``SummonDB.Rules.Graph.BoundedReuse.bfsDepthReuseRule,
    ``SummonDB.Rules.Graph.BoundedReuse.iteration_run_bfs_depth_reuse, ``standardRegistry,
    ``SummonDB.Tests.Graph.Independent.bfs_depth_reuse_all_db,
    "Reuse a shallower bounded DISTINCT traversal"⟩,
   ⟨"graph.redundant-label-check", ``SummonDB.Rules.Graph.Anchor.redundantLabelCheckRule,
    ``SummonDB.Rules.Graph.Pruning.conjunctsEntail_sound, ``standardRegistry,
    ``SummonDB.Tests.Graph.Independent.redundant_label_check_all_db,
    "Eliminate a repeated label restriction implied by certified row predicates"⟩,
   ⟨"subq.exists-semijoin", ``SummonDB.Rules.Decorrelation.correlateDecorrelateRule,
    ``SummonDB.Rules.Decorrelation.correlateDecorrelate_equivalent, ``standardRegistry,
    ``SummonDB.Tests.Rules.Reuse.Acceptance.corrSemiDupOuter_sound,
    "Unnest existential correlation with duplicate outer rows"⟩,
   ⟨"mat.subplan-reuse", ``SummonDB.Rules.Materialization.equivShareRule,
    ``SummonDB.Rules.Materialization.equivShare_equivalent, ``standardRegistry,
    ``SummonDB.Tests.Rules.Reuse.Acceptance.staleViewMultiRoot_equiv,
    "Share equivalent producers while preserving distinct snapshot times"⟩,
   SummonDB.Tests.Coverage.AccessPrewherePushdown.evidence,
   SummonDB.Tests.Coverage.AggTwoPhase.evidence,
   SummonDB.Tests.Coverage.ColAggTableElim.evidence,
   SummonDB.Tests.Coverage.ColAndRestrictionPushdown.evidence,
   SummonDB.Tests.Coverage.ColBitmapIndex.evidence,
   SummonDB.Tests.Coverage.ColCandidateListAlgebra.evidence,
   SummonDB.Tests.Coverage.ColDeleteVectorPush.evidence,
   SummonDB.Tests.Coverage.ColDictFilter.evidence,
   SummonDB.Tests.Coverage.ColGlobalDict.evidence,
   SummonDB.Tests.Coverage.ColIndexOrDocvaluesChoice.evidence,
   SummonDB.Tests.Coverage.ColOrderIndex.evidence,
   SummonDB.Tests.Coverage.ColPartFilterMissCache.evidence,
   SummonDB.Tests.Coverage.ColPrewhereStage.evidence,
   SummonDB.Tests.Coverage.ColRleExec.evidence,
   SummonDB.Tests.Coverage.ColSubcolumnPrune.evidence,
   SummonDB.Tests.Coverage.ColTermDictFacetPushdown.evidence,
   SummonDB.Tests.Coverage.CostDopFeedback.evidence,
   SummonDB.Tests.Coverage.CostFeedback.evidence,
   SummonDB.Tests.Coverage.CostMemoryGrantFeedback.evidence,
   SummonDB.Tests.Coverage.CostSecondaryStats.evidence,
   SummonDB.Tests.Coverage.CostSupportFunctions.evidence,
   SummonDB.Tests.Coverage.ExprArithSimplify.evidence,
   SummonDB.Tests.Coverage.ExprDecimalReduce.evidence,
   SummonDB.Tests.Coverage.ExprDistinctFromSimplify.evidence,
   SummonDB.Tests.Coverage.ExprIsBoolSimplify.evidence,
   SummonDB.Tests.Coverage.ExprParamFold.evidence,
   SummonDB.Tests.Coverage.ExprRedundantPred.evidence,
   SummonDB.Tests.Coverage.GraphAnchor.evidence,
   SummonDB.Tests.Coverage.GraphOptionalElim.evidence,
   SummonDB.Tests.Coverage.GraphOrdered.evidence,
   SummonDB.Tests.Coverage.GraphPathMatElide.evidence,
   SummonDB.Tests.Coverage.GraphQppBoundaryPredicates.evidence,
   SummonDB.Tests.Coverage.GraphQppToVarexpand.evidence,
   SummonDB.Tests.Coverage.GraphTriadic.evidence,
   SummonDB.Tests.Coverage.JoinFullToLeft.evidence,
   SummonDB.Tests.Coverage.MatPartial.evidence,
   SummonDB.Tests.Coverage.MergeSetopFlatten.evidence,
   SummonDB.Tests.Coverage.MergeView.evidence,
   SummonDB.Tests.Coverage.OrderBushy.evidence,
   SummonDB.Tests.Coverage.OrderGenetic.evidence,
   SummonDB.Tests.Coverage.OrderGreedy.evidence,
   SummonDB.Tests.Coverage.PhysShuffleUnionPushdown.evidence,
   SummonDB.Tests.Coverage.PredHavingGroupingSets.evidence,
   SummonDB.Tests.Coverage.PredJoinDerive.evidence,
   SummonDB.Tests.Coverage.PredOrExpansion.evidence,
   SummonDB.Tests.Coverage.PredPullup.evidence,
   SummonDB.Tests.Coverage.PredPushdownAgg.evidence,
   SummonDB.Tests.Coverage.PredPushdownSetop.evidence,
   SummonDB.Tests.Coverage.PredPushdownWindow.evidence,
   SummonDB.Tests.Coverage.ProjExprPushdown.evidence,
   SummonDB.Tests.Coverage.RecOrderedQueue.evidence,
   SummonDB.Tests.Coverage.RecUsingKey.evidence,
   SummonDB.Tests.Coverage.SetopAggPushdown.evidence,
   SummonDB.Tests.Coverage.SetopJoinDistribute.evidence,
   SummonDB.Tests.Coverage.SetopMerge.evidence,
   SummonDB.Tests.Coverage.SortKeyReduce.evidence,
   SummonDB.Tests.Coverage.SortSplitSpanUnion.evidence,
   SummonDB.Tests.Coverage.StreamDistinctOnDedup.evidence,
   SummonDB.Tests.Coverage.StreamIncremental.evidence,
   SummonDB.Tests.Coverage.StreamIntervalJoinConvert.evidence,
   SummonDB.Tests.Coverage.StreamMonotonicAggCollapse.evidence,
   SummonDB.Tests.Coverage.StreamSkewSaltedDistinct.evidence,
   SummonDB.Tests.Coverage.StreamSkewSaltedJoin.evidence,
   SummonDB.Tests.Coverage.SubqMagicDecorrelate.evidence,
   SummonDB.Tests.Coverage.SubqSjMaterialization.evidence,
   SummonDB.Tests.Coverage.SubqUncorrelatedOnce.evidence,
   SummonDB.Tests.Coverage.WinFrameOptimize.evidence,
   SummonDB.Tests.Coverage.WinToAgg.evidence]

private def report : CoverageReport := ⟨evidence⟩

def checkedTopics := report.checked
def remainingTopics := report.remaining

run_cmd do
  let env ← Lean.getEnv
  if let .error msg := report.audit env then throwError msg
  if (audit env (evidence ++ evidence)).isOk then throwError "Duplicate evidence accepted"
  for e in evidence do
    if (audit env [{ e with proof := e.implementation }]).isOk then
      throwError "Non-theorem evidence accepted"

#guard checkedTopics.all topics.contains
#guard checkedTopics.eraseDups.length == checkedTopics.length
#guard checkedTopics.length + remainingTopics.length == topics.length
#eval (checkedTopics.length, remainingTopics.length, topics.length, standardRules.length)

end SummonDB.Tests
