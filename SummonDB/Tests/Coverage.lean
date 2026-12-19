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
  { stats := {rows := fun _ => 100, selectivity := fun _ => 1000}, passes := [pushDown] }

#guard opt.checkedGraph (fun _ => some [.number]) q == some pushed
#guard opt.checkedGraph (fun _ => some [.number]) q (some 1) == some pushed

theorem projectionSound (db : DB) (g : Graph) :
    eval db (step pushDown g) = eval db g := step_sound _ _ _

theorem exactRegression (g : MultiRoot) :
    opt.cost [] (opt.outputs g).graph ≤ opt.cost [] (opt.outputs g (some 1)).graph :=
  opt.outputs_optimal _ _ (optimize_mem _ _ _ _)

theorem compositeRegression :
    Statistics.compositeNDV [[1,1],[1,1],[2,2],[.null,2]] [0,1] = 2 := by decide

private def evidence : List Evidence :=
  [⟨"pred.pushdown-project", ``filterThroughProject, ``projectionSound, ``schedule,
    ``projectRegression, "Projection substitution into calc for the closed expression language"⟩,
   ⟨"join.empty-prune", ``joinReduceRule, ``step_joinReduce_sound, ``structuralRule,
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
   ⟨"cost.plan-choice", ``optimize, ``optimal, ``Optimizer.graph, ``exactRegression,
    "Minimum modeled price over scheduled pass subsequences"⟩,
   ⟨"phys.join-algo", ``SummonDB.Physical.selectInnerJoin, ``SummonDB.Physical.selectInnerJoin_sound,
    ``SummonDB.Execution.runNode, ``Physical.Acceptance.dup_exact_refinement,
    "Inner join selection among nested loop, hash and verified index lookup"⟩]

run_cmd do
  let env ← Lean.getEnv
  if let .error msg := audit env evidence then throwError msg
  if (audit env (evidence ++ evidence)).isOk then throwError "Duplicate evidence accepted"
  for e in evidence do
    if (audit env [{ e with proof := e.implementation }]).isOk then
      throwError "Non-theorem evidence accepted"

end SummonDB.Tests
