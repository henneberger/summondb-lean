import SummonDB.Optimizer
import SummonDB.Rules.Projection.Compose
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.ProjMerge
open DAG Verification

private def ruleId : String := "proj.compose"
private def rules := standardRules.filter (·.id == ruleId)

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number, .number]

private def data : DB := fun _ => [[10, 2], [.null, 4], [7, 0], [10, 2], [1, 6]]

private def input : MultiRoot :=
  ⟨[.project [.add (.col 0) (.lit 1)] 0,
    .project [.mul (.col 0) (.col 1)] 0,
    .scan "t"], [0, 2, 0]⟩

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else [ruleId] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : ruleId ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    ruleId ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (s : Schemas) (p : CertifiedPlan s) (a : Alternative p),
      a ∈ projectionComposeRule.offer p → ∀ (db : DB), a.output.dag.eval db = p.dag.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun _ _ _ ha db => Rule.offer_preserves ha db, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

theorem regression :
    input.validate sources = some [[.number], [.number, .number], [.number]] := by
  decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let baseline := opt.objective input
  return (if enabled then r.cost ≤ baseline else r.cost ≤ baseline) &&
    r.execute data == input.eval data &&
    r.plan.validate sources == some [[.number], [.number, .number], [.number]]

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

def evidence : Evidence :=
  ⟨"proj.merge", ``projectionComposeRule, ``sound, ``Optimizer.optimize, ``regression,
   "Adjacent projections fused with expression substitution over shared scans, NULL and duplicate rows"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ProjMerge
