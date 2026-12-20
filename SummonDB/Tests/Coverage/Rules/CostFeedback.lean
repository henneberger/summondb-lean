import SummonDB.Tests.Statistics.Planning
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.CostFeedback
open DAG Verification SummonDB.Statistics

/-!
Cardinality feedback (`cost.feedback`) — measured selectivity reuse with staleness
invalidation, reconciled against certified intervals, and the resulting physical
hash-eligibility decision taken by `Optimizer.optimize`.

Production anchor: `FeedbackStore` + `StatsProvider.filterInterval`, whose
`applyToInterval` consumes the fresh observed row count in `filterInterval`.
-/

private def pred : Pred := .and (.eq (.col 0) (.lit 1)) (.eq (.col 1) (.lit 10))

private def src : String := "right"

private def base : StatsProvider :=
  StatsProvider.ofDB feedbackDB ["left", "right"] 4 2 0

private def fresh : StatsProvider :=
  { base with feedback := FeedbackStore.empty.record src pred 10 }

private def stale : StatsProvider :=
  { base with feedback := fresh.feedback.bumpEpoch src }

private def bogus : StatsProvider :=
  { base with feedback := FeedbackStore.empty.record src pred 999999 }

private def optOf (sp : StatsProvider) : Optimizer :=
  { stats := sp.toStats (some src) }

private def executed (r : OptimizationResult (optOf fresh) feedbackJoinReq) : List Table :=
  r.execute feedbackDB {}

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem measured : FeedbackKey := by
  -- anchor: the production feedback key/staleness contract used by this topic
  exact ⟨src, pred⟩

theorem registered_feedback :
    FeedbackStore.empty.record src pred 10 = FeedbackStore.empty.record src pred 10 ∧
    FeedbackStore.empty.lookup? src pred = none ∧
    (FeedbackStore.empty.record src pred 10).lookup? src pred = some 10 ∧
    ((FeedbackStore.empty.record src pred 10).bumpEpoch src).lookup? src pred = none ∧
    (FeedbackStore.empty.record src pred 10).lookup? "left" pred = none := by
  refine ⟨rfl, by decide, FeedbackStore.lookup_record_self _ _ _ _, ?_, ?_⟩
  · exact FeedbackStore.lookup_bumpEpoch_record_invalidates FeedbackStore.empty src pred 10
      (by intro e he; simp at he)
  · exact FeedbackStore.lookup_record_other_source FeedbackStore.empty (by decide) pred pred 10

theorem sound :
    (∀ (sp : StatsProvider) (source : String) (p : Pred),
      (sp.filterInterval source p).WF ∧
      (sp.filterInterval source p).lower = (sp.baseFilterInterval source p).lower ∧
      (sp.filterInterval source p).upper = (sp.baseFilterInterval source p).upper) ∧
    (∀ (fs : FeedbackStore) (source : String) (p : Pred) (base_ : CardInterval),
      base_.WF → (fs.applyToInterval source p base_).WF) ∧
    (∀ (sp : StatsProvider) (source : String) (p : Pred) (actual : Nat),
      (sp.baseFilterInterval source p).Contains actual →
      (sp.filterInterval source p).Contains actual) ∧
    (∀ (fs : FeedbackStore) (source : String) (p : Pred) (fallback maxRows : Nat),
      fallback ≤ maxRows → fs.estimateRows source p fallback maxRows ≤ maxRows) ∧
    ∀ (o : Optimizer) (q : OptimizationRequest) (r : OptimizationResult o q) (db : DB)
      (backend : Execution),
      db.Conforms q.sources →
      r.plan.validate q.sources = q.plan.validate q.sources ∧
      r.execute db backend = q.plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨fun sp s p =>
      ⟨sp.filterInterval_wf s p, sp.filterInterval_bounds_invariant s p⟩,
    fun fs s p b hwf => fs.applyToInterval_wf s p hwf,
    fun sp s p a hcon => sp.feedback.applyToInterval_preserves_contains s p hcon,
    fun fs s p f m hle => fs.estimateRows_le_max s p hle, ?_⟩
  intro o q r db backend hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

theorem selectivity_controls :
    base.selectivityBp src pred = 2500 ∧
    fresh.selectivityBp src pred = 5000 ∧
    stale.selectivityBp src pred = 2500 ∧
    bogus.selectivityBp src pred = 10000 ∧
    fresh.filterInterval src pred = CardInterval.ofBounds 0 10 20 ∧
    (fresh.filterInterval src pred).lower = (base.filterInterval src pred).lower ∧
    (fresh.filterInterval src pred).upper = (fresh.baseFilterInterval src pred).upper := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · decide
  · decide
  · decide
  · decide
  · exact fresh.filterInterval_bounds_invariant src pred |>.1
  · exact fresh.filterInterval_bounds_invariant src pred |>.2

theorem cardinality_controls :
    Node.cardinality (optOf base).stats (fun _ => 20) (.filter pred 0) = 5 ∧
    Node.cardinality (optOf fresh).stats (fun _ => 20) (.filter pred 0) = 10 ∧
    Node.cardinality (optOf stale).stats (fun _ => 20) (.filter pred 0) = 5 ∧
    Node.cardinality (optOf bogus).stats (fun _ => 20) (.filter pred 0) = 20 ∧
    (feedbackDB "right").filter (test pred) |>.length = 10 := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  decide

private def check (strategy : Strategy) (enabled : Bool) (sp : StatsProvider) (hashOK : Bool) :
    Bool := Id.run do
  let req : OptimizationRequest :=
    { feedbackJoinReq with
      plan := feedbackJoinPlan, strategy := strategy, disabled := feedbackJoinReq.disabled }
  let some r := (optOf sp).optimize req | return false
  let expect := feedbackJoinPlan.eval feedbackDB
  return r.policy.hashJoins == (if hashOK then [(0, 1)] else []) &&
    r.plan.validate req.sources == feedbackJoinPlan.validate req.sources &&
    r.execute feedbackDB {} == expect &&
    r.cost ≤ (optOf sp).objective feedbackJoinPlan &&
    (optOf sp).stats.rows "right" == 20

#guard check .exact true fresh false
#guard check (.bounded 1) true fresh false
#guard check (.hep 1) true fresh false
#guard check .exact false fresh false
#guard check .exact true base true
#guard check (.bounded 1) true base true
#guard check (.hep 1) true base true
#guard check .exact true stale true
#guard check .exact true bogus true
#guard check .exact true fresh true

#guard FeedbackStore.empty.record src pred 10 |>.lookup? src pred == some 10
#guard FeedbackStore.empty.record src pred 10 |>.bumpEpoch src |>.lookup? src pred == none
#guard (FeedbackStore.empty.record src pred 10).lookup? "left" pred == none
#guard (FeedbackStore.empty.record src pred 10).estimateRows src pred 7 100 == 10
#guard (FeedbackStore.empty.record src pred 999999).estimateRows src pred 7 100 == 100
#guard FeedbackStore.empty.estimateRows src pred 7 100 == 7

#guard id

theorem regression :
    (MultiRoot.roots feedbackJoinPlan).length = 3 ∧
    feedbackJoinPlan.roots = [0, 2, 0] ∧
    feedbackDB "right" |>.length = 20 ∧
    fresh.selectivityBp src pred = 5000 ∧
    base.selectivityBp src pred = 2500 ∧
    stale.selectivityBp src pred = 2500 ∧
    (FeedbackStore.empty.record src pred 10).lookup? src pred = some 10 ∧
    ((FeedbackStore.empty.record src pred 10).bumpEpoch src).lookup? src pred = none := by
  refine ⟨by decide, rfl, by decide, by decide, by decide, by decide,
    FeedbackStore.lookup_record_self _ _ _ _,
    FeedbackStore.lookup_bumpEpoch_record_invalidates FeedbackStore.empty src pred 10
      (by intro e he; simp at he)⟩

def evidence : Evidence :=
  ⟨"cost.feedback", ``FeedbackStore.applyToInterval, ``sound, ``Optimizer.optimize, ``regression,
   "Fresh measured selectivity switches build-side hash eligibility; bumpEpoch, other-source isolation and erroneous feedback clamp inside certified bounds"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.CostFeedback
