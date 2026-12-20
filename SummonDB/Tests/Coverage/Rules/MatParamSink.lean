import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.MatParamSink
open DAG Verification Rules.Materialization

private def rules := materializationExtendedRules.filter (·.id == "mat.param-sink")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number]
private def data : DB := fun name =>
  if name == "sales" then [[1], [.null], [4], [4], [5]] else []

private def p : Pred := .eq (.col 0) (.lit 4)
private def paramAgg : Grouping := { calls := [{ fn := .count, filter := p }] }
private def boundAgg : Grouping := { calls := [{ fn := .count, filter := .const true }] }

private def input : MultiRoot :=
  ⟨[.aggregate boundAgg 0, .filter p 2, .tableSpool 0, .aggregate paramAgg 0, .scan "sales"], [0, 2, 0]⟩

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["mat.param-sink"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered :
    "mat.param-sink" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "mat.param-sink" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      ((paramSink.toPass "mat.param-sink").run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources = input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => (paramSink.toPass "mat.param-sink").preserves db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

theorem regression :
    input.validate sources = some [[.number], [.number], [.number]] ∧
    input.eval data = [[[2]], [[2]], [[2]]] := by decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  return r.cost <= opt.objective input &&
    r.execute data == [[[2]], [[2]], [[2]]] &&
    r.plan.validate sources == some [[.number], [.number], [.number]]

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

def evidence : Evidence :=
  ⟨"mat.param-sink", ``paramSink, ``sound, ``Optimizer.optimize, ``regression,
   "Parameterized equality filter over an aggregate sink with NULLs, duplicates, and repeated roots through Optimizer.optimize and execute"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.MatParamSink
