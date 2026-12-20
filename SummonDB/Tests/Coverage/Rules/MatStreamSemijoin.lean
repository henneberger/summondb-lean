import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.MatStreamSemijoin
open DAG Verification Rules.Materialization

private def ruleId : String := "mat.stream-semijoin"
private def rules : List Rule := materializationExtendedRules.filter (·.id == ruleId)

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def child : Node := .scan "child"
private def parent : Node := .scan "parent"

private def existsPlan (kind : JoinKind) : MultiRoot :=
  ⟨[.correlate kind (.eq (.col 0) (.col 1)) none 0 1, parent, child], [0, 2, 0]⟩

private def sources : Schemas := fun _ => some [.number]
private def parentData : Table := [[1], [.null], [4], [4], [5]]
private def childData : Table := [[1], [4], [.null]]

private def data : DB := fun name =>
  if name == "parent" then parentData
  else if name == "child" then childData
  else []

private def request (kind : JoinKind) (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := existsPlan kind, sources, strategy,
    disabled := if enabled then [] else [ruleId] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : ruleId ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    ruleId ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      ((streamAnti.toPass ruleId).run m).eval db = m.eval db) ∧
    ∀ (kind : JoinKind) (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request kind strategy true)),
      db.Conforms (request kind strategy true).sources →
      r.plan.validate (request kind strategy true).sources =
        (existsPlan kind).validate (request kind strategy true).sources ∧
      r.execute db backend = (existsPlan kind).eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => (streamAnti.toPass ruleId).preserves db m, ?_⟩
  intro kind strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

theorem regression :
    (existsPlan .anti).validate sources = some [[.number], [.number], [.number]] ∧
    (existsPlan .semi).validate sources = some [[.number], [.number], [.number]] ∧
    (existsPlan .anti).eval data = [[[.null], [5]], childData, [[.null], [5]]] ∧
    (existsPlan .semi).eval data = [[[1], [4], [4]], childData, [[1], [4], [4]]] := by decide

private def check (kind : JoinKind) (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request kind strategy enabled) | return false
  return r.cost <= opt.objective (existsPlan kind) &&
    r.execute data == (existsPlan kind).eval data &&
    r.plan.validate sources == some [[.number], [.number], [.number]]

#guard check .anti .exact true
#guard check .anti (.bounded 1) true
#guard check .anti (.hep 1) true
#guard check .anti .exact false
#guard check .semi .exact true
#guard check .semi (.bounded 1) true

def evidence : Evidence :=
  ⟨ruleId, ``streamAnti, ``sound, ``Optimizer.optimize, ``regression,
   "Correlated semi/anti join stream rewrite preserves multi-root evaluation, NULLs, duplicates, and schemas through Optimizer.optimize and execute"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.MatStreamSemijoin
