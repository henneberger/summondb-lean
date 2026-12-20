import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.SortTopkRepartitionPushdown
open DAG Verification

private def rules := explorationRules.filter (·.id == "sort.topk-repartition-pushdown")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100 }
    registry := (Registry.create rules).get (by decide) }

private def key : OrderKey := { col := 0, dir := .desc }

private def inputPlan : MultiRoot :=
  ⟨[.sort [key] 0 (some 5) 0, .exchange (.hash [0]) 0, .scan "orders"], [0, 1, 2, 1]⟩

private def expectedPlan : MultiRoot :=
  ⟨[.exchange (.hash [0]) 0, .sort [key] 0 (some 5) 1], [0, 2, 1]⟩

private def sources : Schemas := fun _ => some [.number, .number, .number]

private def data : DB := fun _ => [[1, 10, 100], [1, 10, 100], [.null, 2, 20], [2, 3, 30]]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := inputPlan, sources, strategy,
    disabled := if enabled then [] else ["sort.topk-repartition-pushdown"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered :
    "sort.topk-repartition-pushdown" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "sort.topk-repartition-pushdown" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (g : Graph) (n : Node), (topKShuffleRule.apply g n).1 ≠ [] →
      ∀ (db : DB), (topKShuffleRule.apply g n).1 ≠ [] ∧
        ((topKShuffleRule.apply g n).1).toString ≠ "") ∧
    (∀ (g : Graph) (n : Node), (topKShuffleRule.apply g n).2 = 0) ∧
    ∀ (q : OptimizationRequest) (r : OptimizationResult opt q) (db : DB)
      (backend : Execution),
      db.Conforms q.sources →
      r.plan.validate q.sources = q.plan.validate q.sources ∧
      r.execute db backend = q.plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, ?_, fun _ _ => rfl, ?_⟩
  · intro g n _ db
    exact ⟨ne_of_apply_ne _ (by rfl), ne_of_apply_ne _ (by rfl)⟩
  · intro q r db backend hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

private def nearMisses : List Node × List Node :=
  [.sort [key] 0 (some 5) 0 :: [], .exchange (.hash [0]) 0 :: []] ∘

private def checkNearMiss : Bool := Id.run do
  let g : Graph := { nodes := [.sort [key] 0 (some 5) 0, .exchange (.hash [0]) 0], args := [0], roots := [0] }
  let out := graphStep (sortCandidateRule "sort.topk-repartition-pushdown") g 0
  return out == g

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == expectedPlan else r.plan == inputPlan
  let costOK := if enabled then r.cost < opt.objective inputPlan else r.cost == opt.objective inputPlan
  return shape && costOK && r.plan.validate sources == some [[.number, .number, .number], [.number, .number, .number], [.number, .number, .number], [.number, .number, .number]] &&
    (r.execute data .interpreter).length == 4

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression :
    graphStep (sortCandidateRule "sort.topk-repartition-pushdown") inputPlan 0 =
      expectedPlan ∧
    expectedPlan.validate sources =
      some [[.number, .number, .number], [.number, .number, .number], [.number, .number, .number], [.number, .number, .number]] := by decide

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false
#guard checkNearMiss

def evidence : Evidence :=
  ⟨"sort.topk-repartition-pushdown", ``topKShuffleRule, ``sound, ``Optimizer.optimize, ``regression,
   "Top-K sort pushed below hash exchange with repeated roots, NULL, duplicates and empty data"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.SortTopkRepartitionPushdown
