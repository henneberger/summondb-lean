import SummonDB.Optimizer
import SummonDB.Rules.Graph.Registry
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.RecInvariantBuildSide
open DAG Verification SummonDB.Rules.Graph

private def ruleId : String := "rec.invariant-build-side"
private def rules := standardRules.filter (·.id == ruleId)

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def step : Iteration :=
  { all := false, limit := 2, condition := .eq (.col 1) (.col 2), project := [.col 0, .col 3] }

private def input : MultiRoot :=
  ⟨[.filter (.eq (.col 1) (.lit 7)) 0,
    .repeatUnion step 0 1,
    .values [.number, .number] [[1, 7], [7, 3], [1, 7]],
    .scan "edge"],
   [0, 1, 0]⟩

private def sources : Schemas := fun _ => some [.number, .number]

private def data : DB := fun name =>
  if name == "edge" then [[7, 7], [7, 4], [.null, .null], [7, 7], [4, 5]] else []

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else [ruleId] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : ruleId ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    ruleId ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      ((Frontier.invariantBuild.toPass ruleId).run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => (Frontier.invariantBuild.toPass ruleId).preserves db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

theorem regression :
    input.validate sources =
      some [[.number, .number], [.number, .number], [.number, .number]] := by decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let baseline := opt.objective input
  return (r.cost ≤ baseline) &&
    r.execute data == input.eval data &&
    r.plan.validate sources ==
      some [[.number, .number], [.number, .number], [.number, .number]]

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

def evidence : Evidence :=
  ⟨"rec.invariant-build-side", ``Frontier.invariantBuild, ``sound, ``Optimizer.optimize, ``regression,
   "Keep loop-invariant relationship build side reused via tableSpool across recursive iterations"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.RecInvariantBuildSide
