import SummonDB.Optimizer
import SummonDB.Rules.Projection.Literals
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.ProjLiteralLifting
open DAG Verification

private def ruleId : String := "proj.literal-lifting"
private def rules := standardRules.filter (·.id == ruleId)

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def itemsRows : Table := [[1], [.null], [4], [4], [5]]
private def data : DB := fun _ => itemsRows
private def sources : Schemas := fun _ => some [.number]

private def input : MultiRoot :=
  ⟨[.tableSpool 0, .project [.lit 7, .col 0, .lit 8, .col 0] 0, .scan "items"],
   [0, 2, 0]⟩

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else [ruleId] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : ruleId ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    ruleId ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      ((literalLiftingExpansion.toPass ruleId).run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => (literalLiftingExpansion.toPass ruleId).preserves db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

theorem regression :
    input.validate sources =
      some [[.number, .number, .number, .number], [.number], [.number, .number, .number, .number]] := by
  decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let baseline := opt.objective input
  return (if enabled then r.cost ≤ baseline else r.cost ≤ baseline) &&
    r.execute data == input.eval data &&
    r.plan.validate sources ==
      some [[.number, .number, .number, .number], [.number], [.number, .number, .number, .number]]

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

def evidence : Evidence :=
  ⟨"proj.literal-lifting", ``literalLiftingExpansion, ``sound, ``Optimizer.optimize, ``regression,
   "Lift constant literal projection slots out of a tableSpool with restore wrapper, NULL and duplicate rows"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ProjLiteralLifting
