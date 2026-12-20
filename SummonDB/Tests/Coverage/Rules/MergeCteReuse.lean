import SummonDB.Rules.Materialization.EquivShare
import SummonDB.Rules.Materialization.UnionReuse
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.MergeCteReuse
open DAG Verification Rules.Materialization

private def rules := materializationFamily.filter (·.id == "materialize.share")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

/-- One materialized spool consumed by three outputs, plus the shared source. -/
private def input : MultiRoot :=
  ⟨[.tableSpool 2, .tableSpool 1, .tableSpool 0, .scan "lhs"], [0, 3, 1]⟩

private def shared : MultiRoot :=
  ⟨[.tableSpool 2, .tableSpool 1, .tableSpool 0, .scan "lhs"], [0, 3, 1]⟩

private def data : DB := fun name =>
  if name == "lhs" then [[1], [.null], [4], [4]] else [[9]]

private def sources : Schemas := fun _ => some [.number]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["materialize.share"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "materialize.share" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "materialize.share" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (spoolInline.run m).eval db = m.eval db) ∧
    (∀ (m : MultiRoot) (db : DB), (equivShare.run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources = input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => spoolInline.preserves db m,
    fun m db => equivShare.preserves db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

theorem equivShare_preserves :
    ∀ (g : Graph) (db : DB) (s : Schema),
      validate sources g = some s →
      eval db (equivShare.apply g) = eval db g ∧
      validate sources (equivShare.apply g) = some s := by
  intro g db s h
  exact ⟨equivShare_equivalent g db, equivShare_validate sources g s h⟩

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let expected := [data "lhs", data "lhs", data "lhs"]
  return r.cost <= opt.objective input && r.execute data == expected &&
    r.plan.validate sources == some [[.number], [.number], [.number]]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression :
    input.validate sources = some [[.number], [.number], [.number]] ∧
    input.eval data = [data "lhs", data "lhs", data "lhs"] := by decide

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

#guard Id.run do
  let some r := opt.optimize (request .exact true) | return false
  return r.plan.roots.length == 3 && r.execute data == [data "lhs", data "lhs", data "lhs"]

def evidence : Evidence :=
  ⟨"merge.cte-reuse", ``equivShareRule, ``sound, ``Optimizer.optimize, ``regression,
   "Share one materialized CTE among repeated references with NULL and duplicate rows"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.MergeCteReuse
