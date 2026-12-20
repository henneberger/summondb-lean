import SummonDB.Optimizer
import SummonDB.Rules.Materialization.EquivShare
import SummonDB.Rules.Materialization.UnionReuse
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.MergeCteReuse
open DAG Verification

private def rules := materializationFamily.filter (·.id == "materialize.share")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

/-- One materialized spool consumed by three outputs, plus the shared source. -/
private def input : MultiRoot :=
  ⟨[.tableSpool 0, .tableSpool 0, .scan "lhs", .tableSpool 0], [0, 3, 1]⟩

private def shared : MultiRoot :=
  ⟨[.tableSpool 1, .tableSpool 1, .scan "lhs", .tableSpool 1], [0, 3, 1]⟩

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
    (∀ (m : MultiRoot) (db : DB), (resolveTransparent m).eval db = m.eval db) ∧
    (∀ (m : MultiRoot) (db : DB), (spoolInline m).eval db = m.eval db) ∧
    (∀ (m : MultiRoot) (db : DB), (equivShare m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources = input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => resolveTransparent_exec m db,
    fun m db => spoolInline_equivalent m db, fun m db => equivShare_equivalent m db, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

theorem equivShare_preserves :
    ∀ (m : MultiRoot) (db : DB), db.Conforms sources →
      (equivShare m).eval db = m.eval db ∧
      (equivShare m).validate sources = m.validate sources := by
  intro m db _
  exact ⟨equivShare_equivalent m db, equivShare_validate m⟩

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == shared else r.plan == input
  let costOK := if enabled then r.cost < opt.objective input else r.cost == opt.objective input
  let expected := [data "lhs", data "lhs", data "lhs", data "lhs"]
  return shape && costOK && r.execute data == expected &&
    r.plan.validate sources == some [[.number], [.number], [.number], [.number]]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression :
    MultiRoot.step (spoolInlineRule) input = shared ∧
    shared.validate sources = some [[.number], [.number], [.number], [.number]] ∧
    (SharedSpool.rewriteUnique input).getD input = shared := by decide

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

#guard Id.run do
  let some r := opt.optimize (request .exact true) | return false
  return r.plan.roots == [0, 3, 1] && (r.plan.graph.getD 1 .empty).isSpool

def evidence : Evidence :=
  ⟨"merge.cte-reuse", ``equivShareRule, ``sound, ``Optimizer.optimize, ``regression,
   "Share one materialized CTE among repeated references with NULL and duplicate rows"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.MergeCteReuse
