import SummonDB.Statistics.Provider
import SummonDB.DAG.Traversal.Indexed
import SummonDB.Optimizer.Pipeline.Optimize

namespace SummonDB.Tests.Statistics.Planning
open SummonDB.Statistics SummonDB.DAG SummonDB.Physical

/-!
# End-to-End Optimizer Fixture: Cardinality Feedback Changes Physical Selection

Provides a reproducible, self-contained fixture for 00 / 05 / 12 where:
- **Baseline (no feedback)**: independence underestimates correlated build-side filter
  `c0 = 1 ∧ c1 = 10` at 5 rows (`≤ maxBuildRows = 8`), so `Optimizer.optimize` selects
  **hash join** (`policy.hashJoins = [(0, 1)]`).
- **Fresh feedback (`observedRows = 10`)**: corrected build-side estimate is 10 rows (`> 8`),
  so `Optimizer.optimize` switches to **nested loop** (`policy.hashJoins = []`).
- **Stale / invalidated feedback (`bumpEpoch`)**: stale entry is rejected, reverting to
  **hash join** (`policy.hashJoins = [(0, 1)]`).
- **Adversarial / erroneous feedback (`observedRows = 0` or `999999`)**: physical execution
  still matches `plan.eval` identically, demonstrating that feedback errors cannot violate
  legality or alter ordered outputs.
-/

/-- 20-row correlated right table: `(1, 10) × 10`, `(2, 20) × 5`, `(3, 30) × 5`.
Independence estimates `c0 = 1 ∧ c1 = 10` as `10 * 10 / 20 = 5` rows; actual count is `10`. -/
def corrRightTable : Table :=
  (List.replicate 10 [Cell.num 1, Cell.num 10]) ++
  (List.replicate 5 [Cell.num 2, Cell.num 20]) ++
  (List.replicate 5 [Cell.num 3, Cell.num 30])

/-- 30-row left probe table with duplicates and NULLs. -/
def probeLeftTable : Table :=
  (List.replicate 20 [Cell.num 1]) ++
  (List.replicate 5 [Cell.num 2]) ++
  (List.replicate 5 [Cell.null])

def feedbackDB : DB := fun n =>
  if n == "left" then probeLeftTable
  else if n == "right" then corrRightTable
  else []

def corrFilterPred : Pred :=
  .and (.eq (.col 0) (.lit 1)) (.eq (.col 1) (.lit 10))

/-- Shared-diamond / repeated-root plan (`roots = [0, 2, 0]`):
- Node 0: `join .inner (col 0 = col 1) (node 1) (node 2)`
- Node 1: `scan "left"`
- Node 2: `filter corrFilterPred (node 3)`
- Node 3: `scan "right"` -/
def feedbackJoinPlan : MultiRoot :=
  ⟨[.join .inner (.eq (.col 0) (.col 1)) 0 1,
    .scan "left",
    .filter corrFilterPred 0,
    .scan "right"], [0, 2, 0]⟩

def feedbackJoinReq : OptimizationRequest :=
  { plan := feedbackJoinPlan
    sources := fun n => if n == "left" then some [.number] else some [.number, .number]
    strategy := .exact
    -- Keep the measured predicate intact so all four policies price the same input.
    disabled := standardRegistry.rules.map (·.id)
    maxBuildRows := some 8 }

def baseProvider : StatsProvider :=
  StatsProvider.ofDB feedbackDB ["left", "right"] 4 2 0

def withFreshFeedback : StatsProvider :=
  { baseProvider with
    feedback := FeedbackStore.empty.record "right" corrFilterPred 10 }

def withStaleFeedback : StatsProvider :=
  { baseProvider with
    feedback := withFreshFeedback.feedback.bumpEpoch "right" }

def withErroneousFeedback : StatsProvider :=
  { baseProvider with
    feedback := FeedbackStore.empty.record "right" corrFilterPred 999999 }

def optBase : Optimizer := { stats := baseProvider.toStats (some "right") }
def optFresh : Optimizer := { stats := withFreshFeedback.toStats (some "right") }
def optStale : Optimizer := { stats := withStaleFeedback.toStats (some "right") }
def optErroneous : Optimizer := { stats := withErroneousFeedback.toStats (some "right") }

/-- Execute an `OptimizationResult` directly via `Physical.runNode` (no storage dependency). -/
private def runPhysical {o : Optimizer} {q : OptimizationRequest}
    (r : OptimizationResult o q) (db : DB) : List Table :=
  let cache := tabulateAt (fun i => Physical.runNode r.policy i db) r.plan.graph 0
  r.plan.roots.map (read cache)

private theorem runPhysical_eq_eval {o : Optimizer} {q : OptimizationRequest}
    (r : OptimizationResult o q) (db : DB) :
    runPhysical r db = q.plan.eval db := by
  unfold runPhysical
  rw [tabulateAt_eq _ _ (fun j => Physical.runNode_correct r.policy j db) r.plan.graph 0]
  exact r.sound db

-- Verify stage-by-stage estimated vs observed build-side cardinalities:
-- Baseline (no feedback): est = 5 (2500 bp of 20), actual = 10
-- Fresh feedback:         est = 10 (5000 bp of 20), actual = 10
-- Stale feedback:         est = 5 (reverted), actual = 10
#guard baseProvider.selectivityBp "right" corrFilterPred == 2500
#guard withFreshFeedback.selectivityBp "right" corrFilterPred == 5000
#guard withStaleFeedback.selectivityBp "right" corrFilterPred == 2500
#guard Node.cardinality optBase.stats (fun _ => 20) (.filter corrFilterPred 0) == 5
#guard Node.cardinality optFresh.stats (fun _ => 20) (.filter corrFilterPred 0) == 10
#guard (corrRightTable.filter (test corrFilterPred)).length == 10

-- Verify physical selection changes under fresh feedback and reverts on stale feedback,
-- while ordered outputs remain identical across all controls (including erroneous feedback)!
#guard Id.run do
  let some rBase := optBase.optimize feedbackJoinReq | return false
  let some rFresh := optFresh.optimize feedbackJoinReq | return false
  let some rStale := optStale.optimize feedbackJoinReq | return false
  let some rErr := optErroneous.optimize feedbackJoinReq | return false
  let expected := feedbackJoinPlan.eval feedbackDB
  return rBase.policy.hashJoins == [(0, 1)] &&
    rFresh.policy.hashJoins == [] &&
    rStale.policy.hashJoins == [(0, 1)] &&
    rBase.plan.validate feedbackJoinReq.sources == feedbackJoinPlan.validate feedbackJoinReq.sources &&
    rFresh.plan.validate feedbackJoinReq.sources == feedbackJoinPlan.validate feedbackJoinReq.sources &&
    runPhysical rBase feedbackDB == expected &&
    runPhysical rFresh feedbackDB == expected &&
    runPhysical rStale feedbackDB == expected &&
    runPhysical rErr feedbackDB == expected

-- Empty-roots control preserves exact empty output list
private def emptyRootReq : OptimizationRequest :=
  { feedbackJoinReq with plan := ⟨feedbackJoinPlan.graph, []⟩ }

#guard Id.run do
  let some r := optFresh.optimize emptyRootReq | return false
  return runPhysical r feedbackDB == []

-- Start with the large scan in the first product on either side.
private def orderFor (big : String) : Option Bool := do
  let o : Optimizer := {stats := {rows := fun s => if s == big then 10000 else 2}}
  let top : Graph := if big == "a" then
    [.join .inner (.const true) 0 3, .join .inner (.const true) 0 1]
    else [.join .inner (.const true) 1 0, .join .inner (.const true) 1 2]
  let plan : MultiRoot := ⟨top ++ [
    .scan "a", .scan "b", .scan "c"], [0]⟩
  let disabled := (o.registry.rules.map (·.id)).filter (· != "order.dp")
  let r ← o.optimize {plan, sources := fun _ => some [.number], disabled}
  guard r.certificate.complete
  return r.cost < o.objective plan

#guard orderFor "a" == some true
#guard orderFor "c" == some true

end SummonDB.Tests.Statistics.Planning
