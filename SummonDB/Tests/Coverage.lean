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
  [⟨"pred.pushdown-project", ``filterThroughProject, ``projectionSound, ``standardRegistry,
    ``projectRegression, "Projection substitution into calc for the closed expression language"⟩,
   ⟨"join.empty-prune", ``joinReduceRule, ``step_joinReduce_sound, ``standardRegistry,
    ``Rules.Join.Acceptance.antiUnknownRegression,
    "Constant false and unknown conditions for inner, semi and anti joins"⟩,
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
    "Share equivalent producers while preserving distinct snapshot times"⟩]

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
