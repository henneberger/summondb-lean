import SummonDB.Optimizer
import SummonDB.Rules.Graph.Registry
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.RecLateMat
open DAG Verification

private def ruleId : String := "rec.late-mat"
private def rules := standardRules.filter (·.id == ruleId)

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun name =>
  if name == "seed" then some [.number]
  else if name == "edge" then some [.number, .number]
  else none

private def step : Iteration :=
  { condition := .eq (.col 0) (.col 1), project := [.col 2], all := true, limit := 2 }

private def input : MultiRoot :=
  ⟨[.repeatUnion step 0 1, .scan "seed", .scan "edge"], [0, 1, 0]⟩

private def data : DB := fun name =>
  if name == "seed" then [[1], [.null], [2], [2]]
  else if name == "edge" then [[1, 2], [2, 3], [.null, 1]]
  else []

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else [ruleId] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : ruleId ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    ruleId ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (s : Schemas) (p : CertifiedPlan s), ∀ r ∈ rules, ∀ a ∈ r.offer p,
      ∀ (db : DB), a.output.dag.eval db = p.dag.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun _ _ _ _ _ ha db => Rule.offer_preserves ha db, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

theorem regression :
    input.validate sources = some [[.number], [.number], [.number]] := by decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let baseline := opt.objective input
  return (r.cost ≤ baseline) &&
    r.execute data == input.eval data &&
    r.plan.validate sources == some [[.number], [.number], [.number]]

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

def evidence : Evidence :=
  ⟨"rec.late-mat", ``SummonDB.Rules.Graph.State.lateMaterialize, ``sound, ``Optimizer.optimize, ``regression,
   "Late materialization of wide payload columns across recursive UNION ALL steps"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.RecLateMat
