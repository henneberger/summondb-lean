import SummonDB.Optimizer
import SummonDB.Rules.SetOperation.Registry
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.SetopToFilter
open DAG Verification

private def rules := setOpCandidateRules.filter (·.id == "setop.to-filter")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number]

private def data : DB := fun _ => [[1], [.null], [4], [4], [5]]

private def p0 : Pred := .gt (.col 0) (.lit 1)
private def q0 : Pred := .gt (.lit 5) (.col 0)

private def input (p q : Pred) : MultiRoot :=
  ⟨[.intersect true 0 1, .filter p 1, .filter q 0, .scan "items"], [0, 3, 0]⟩

private def request (p q : Pred) (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input p q, sources, strategy,
    disabled := if enabled then [] else ["setop.to-filter"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "setop.to-filter" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "setop.to-filter" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      ((setOpToFilterRule.toPass "setop.to-filter").run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request p0 q0 strategy true)),
      db.Conforms (request p0 q0 strategy true).sources →
      r.plan.validate (request p0 q0 strategy true).sources =
        (input p0 q0).validate (request p0 q0 strategy true).sources ∧
      r.execute db backend = (input p0 q0).eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => (setOpToFilterRule.toPass "setop.to-filter").preserves db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

theorem regression :
    (input p0 q0).validate sources = some [[.number], [.number], [.number]] ∧
    (input p0 q0).eval data = [[[4], [4]], [[1], [.null], [4], [4], [5]], [[4], [4]]] := by
  decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request p0 q0 strategy enabled) | return false
  let baseline := opt.objective (input p0 q0)
  let costOK := if enabled then r.cost ≤ baseline else r.cost == baseline
  return costOK &&
    r.plan.validate sources == some [[.number], [.number], [.number]] &&
    r.execute data == (input p0 q0).eval data

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

def evidence : Evidence :=
  ⟨"setop.to-filter", ``setOpToFilterRule, ``sound, ``Optimizer.optimize, ``regression,
   "INTERSECT ALL of two filters over one shared scan collapses to a single filter with conjunction"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.SetopToFilter
