import SummonDB.Optimizer
import SummonDB.Rules.Predicate.Registry
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.PredNonnullDemand
open DAG Verification

private def ruleId : String := "scalar.nonnull-simplify"
private def rules := standardRules.filter (·.id == ruleId)

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number]

private def data : DB := fun _ => [[1], [.null], [4], [4], [7]]

private def p : Pred := .and (.gt (.col 0) (.lit 0)) (.neg (.isNull (.col 0)))

private def input : MultiRoot :=
  ⟨[.filter p 0, .scan "items"], [0, 1, 0]⟩

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else [ruleId] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : ruleId ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    ruleId ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      (nonNullSimplify.run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => nonNullSimplify.preserves db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

theorem regression :
    input.validate sources = some [[.number], [.number], [.number]] ∧
    input.eval data = [[[1], [4], [4], [7]], [[1], [.null], [4], [4], [7]], [[1], [4], [4], [7]]] := by
  decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let baseline := opt.objective input
  return (if enabled then r.cost ≤ baseline else r.cost == baseline) &&
    r.execute data == input.eval data &&
    r.plan.validate sources == some [[.number], [.number], [.number]]

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

def evidence : Evidence :=
  ⟨"pred.nonnull-demand", ``nonNullSimplifyRule, ``sound, ``Optimizer.optimize, ``regression,
   "Strict comparison demands non-null arguments across shared scans and repeated roots"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.PredNonnullDemand
