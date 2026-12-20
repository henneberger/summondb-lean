import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.MatResultCache
open DAG Verification Rules.Materialization

private def rules := materializationExtendedRules.filter (·.id == "mat.result-cache")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def point (n : Cell) : Pred := .eq (.col 0) (.lit n)

private def data : DB := fun name =>
  if name == "items" then [[4], [.null], [4], [9], [4]] else []

private def input : MultiRoot :=
  ⟨[.filter (point 4) 0, .tableSpool 0, .filter (point 4) 0, .scan "items"], [0, 2, 0]⟩

private def expected : Table := [[4], [4], [4]]

private def sources : Schemas := fun _ => some [.number]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["mat.result-cache"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "mat.result-cache" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "mat.result-cache" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      ((resultCache.toPass "mat.result-cache").run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources = input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => (resultCache.toPass "mat.result-cache").preserves db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

theorem substitution :
    resultCache.apply [.scan "items"] (.scan "items") = .keep (.scan "items") := rfl

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem regression :
    input.eval data = [expected, expected, expected] ∧
    input.validate sources = some [[.number], [.number], [.number]] := by decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  return r.cost <= opt.objective input &&
    r.execute data == [expected, expected, expected] &&
    r.plan.validate sources == some [[.number], [.number], [.number]]

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

def evidence : Evidence :=
  ⟨"mat.result-cache", ``resultCache, ``sound, ``Optimizer.optimize, ``regression,
   "Result cache reuse rule preserves multi-root evaluation, schema validation, and cost bound through Optimizer.optimize across exact/bounded/hep and disabled control"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.MatResultCache
