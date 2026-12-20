import SummonDB.Optimizer
import SummonDB.Rules.Graph.Registry
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.RecKeyStateJoin
open DAG Verification SummonDB.Rules.Graph

private def ruleId : String := "rec.key-state-join"
private def rules := standardRules.filter (·.id == ruleId)

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 4 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun name =>
  if name == "seed" then some [.number]
  else if name == "edge" then some [.number, .number]
  else none

private def shared : MultiRoot :=
  ⟨[.join .inner (.eq (.col 0) (.col 1)) 0 1, .scan "seed", .scan "edge"], [0, 1, 0]⟩

private def data : DB := fun name =>
  if name == "seed" then [[1], [.null], [2], [2]]
  else if name == "edge" then [[1, 2], [2, 3], [.null, 1]]
  else []

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := shared, sources, strategy,
    disabled := if enabled then [] else [ruleId] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : ruleId ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    ruleId ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      ((Frontier.stateJoin.toPass ruleId).run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        shared.validate (request strategy true).sources ∧
      r.execute db backend = shared.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => (Frontier.stateJoin.toPass ruleId).preserves db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

theorem regression :
    shared.validate sources =
      some [[.number, .number, .number], [.number], [.number, .number, .number]] := by decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let baseline := opt.objective shared
  return (r.cost ≤ baseline) &&
    r.execute data == shared.eval data &&
    r.plan.validate sources ==
      some [[.number, .number, .number], [.number], [.number, .number, .number]]

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

def evidence : Evidence :=
  ⟨"rec.key-state-join", ``Frontier.stateJoin, ``sound, ``Optimizer.optimize, ``regression,
   "Correlate recursive key-state join with shared scans, NULL and duplicate rows"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.RecKeyStateJoin
