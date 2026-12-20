import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.MatParameterizedLookupPlan
open DAG Verification Rules.Materialization

private def rules := materializationExtendedRules.filter (·.id == "mat.parameterized-lookup-plan")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def item : Node := .scan "orders"
private def input : MultiRoot :=
  ⟨[.correlate .semi (.eq (.col 0) (.col 1)) none 0 2,
    .project [.col 0] 0, item, .values [.number] [[4]]], [0, 2, 0]⟩

private def sources : Schemas := fun name =>
  if name == "orders" then some [.number] else none

private def data : DB := fun name =>
  if name == "orders" then [[4], [.null], [4], [5]] else []

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["mat.parameterized-lookup-plan"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered :
    "mat.parameterized-lookup-plan" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "mat.parameterized-lookup-plan" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      ((lookupParam.toPass "mat.parameterized-lookup-plan").run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources = input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => (lookupParam.toPass "mat.parameterized-lookup-plan").preserves db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

theorem regression :
    input.validate sources = some [[.number], [.number], [.number]] ∧
    input.eval data = [[[4], [4]], [[4], [.null], [4], [5]], [[4], [4]]] := by decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  return r.cost <= opt.objective input &&
    r.execute data == input.eval data &&
    r.plan.validate sources == some [[.number], [.number], [.number]]

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

def evidence : Evidence :=
  ⟨"mat.parameterized-lookup-plan", ``lookupParam, ``sound, ``Optimizer.optimize, ``regression,
   "Parameterized semi-join bound to singleton parameter values over a repeated root with shared scan, NULLs and duplicates through Optimizer.optimize and execute"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.MatParameterizedLookupPlan
