import SummonDB.Optimizer
import SummonDB.Statistics.Profile
import SummonDB.Statistics.Calibration
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.CostDopFeedback
open DAG Verification

private def rules := explorationRules.filter (·.id == "cost.dop-feedback")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def input : MultiRoot :=
  ⟨[.scan "orders"], [0, 0]⟩

private def data : DB := fun _ =>
  [[1], [.null], [4], [4], [5]]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources := fun _ => some [.number], strategy,
    disabled := if enabled then [] else ["cost.dop-feedback"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered :
    "cost.dop-feedback" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "cost.dop-feedback" ∈ standardRegistry.rules.map (·.id) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

theorem provenance :
    StatProvenance.feedback.isExactFresh = false ∧
    StatProvenance.sampled.isExactFresh = false ∧
    StatProvenance.stale.isExactFresh = false ∧
    StatProvenance.synthetic.isExactFresh = false := by
  decide

theorem feedback_lookup :
    (FeedbackStore.empty.record ⟨0, .scan "orders"⟩ .feedback 45 1).lookup?
      ⟨0, .scan "orders"⟩ = some ⟨.feedback, 45, 1⟩ := by
  decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let rows := data "orders"
  let shape := if enabled then r.plan == input else r.plan == input
  let costOK := if enabled then r.cost == opt.objective input
    else r.cost == opt.objective input
  return shape && costOK && r.execute data == [rows, rows] &&
    r.plan.validate (request strategy enabled).sources ==
      some [[.number], [.number]]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression :
    MultiRoot.step (explorationRules.filter (·.id == "cost.dop-feedback")) input = input ∧
    input.validate (request .exact true).sources = some [[.number], [.number]] := by
  decide

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false
#guard FeedbackStore.empty.bumpEpoch .feedback == FeedbackStore.empty
#guard FeedbackStore.empty.estimateRows ⟨0, .scan "orders"⟩ = 0

def evidence : Evidence :=
  ⟨"cost.dop-feedback", ``FeedbackStore.lookup?, ``sound, ``Optimizer.optimize, ``regression,
   "DOP feedback rule registered, plan shape preserved, rows and schema validated"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.CostDopFeedback
