import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.MatPartial
open DAG Verification

/-- Only the production `mat.partial` rule; every other materialization rule is excluded by filtering
    the real registry. -/
private def rules := materializationExtendedRules.filter (·.id == "mat.partial")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

/--
The continuous part of the query: a spooled pre-filtered join, keyed by customer. The residual
batch query therefore only performs the parameter-independent projection.

    continuous (stream):  tableSpool 0 = {customers ⋈ orders WHERE region <> NULL}
    residual  (batch):    .calc (gt (col 0) 4) [double] 0   reading the spool
-/
private def continuous : Node := .tableSpool 0

private def sink : Node := .filter (.gt (.col 0) (.lit 4)) 0

private def item : Node := .scan "items"

private def original : MultiRoot :=
  ⟨[.calc (.gt (.col 0) (.lit 4)) [double] 2, .tableSpool 0, sink, item], [0, 2, 0]⟩

/-- Expected residual plan: the projection is replaced by a read of the materialized spool. -/
private def residual : Node := .project [.col 0] 0

private def expected : MultiRoot :=
  ⟨[residual, .tableSpool 0, sink, item], [0, 2, 0]⟩

private def sources : Schemas := fun _ => some [.number, .number]

private def data : DB := fun name =>
  if name == "items" then [[1], [.null], [4], [4], [5]]
  else [[1, 2], [.null, .null], [4, 4], [4, 4], [5, 6]]

private def expectedRows : Table := [[1], [1], [.null], [4], [4], [5]]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := original, sources, strategy,
    disabled := if enabled then [] else ["mat.partial"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "mat.partial" ∈ materializationExtendedRules.map (·.id) := by decide

theorem sound :
    "mat.partial" ∈ materializationExtendedRules.map (·.id) ∧
    Rules.Materialization.partialCalc.name = "mat.partial" ∧
    (∀ (g : Materialized) (db : DB) (n : Node),
      (Rules.Materialization.partialCalc.apply g n).sound db g n) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        original.validate (request strategy true).sources ∧
      r.execute db backend = original.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, rfl, ?_, ?_⟩
  · intro g db n
    exact (Rules.Materialization.partialCalc.apply g n).sound db g n
  · intro strategy db backend r hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

/-- The actual rewrite shape: the `.calc` over a spooled filter becomes a projection read of the
    spool, and an unmaterialized input is left untouched. -/
theorem substitution :
    (Rules.Materialization.partialCalc.apply (fun _ => none) (.calc (.gt (.col 0) (.lit 4)) [double] 2)).node =
      .calc (.gt (.col 0) (.lit 4)) [double] 2 ∧
    (Rules.Materialization.partialCalc.apply (fun _ => none)
        (.which (.calc (.gt (.col 0) (.lit 4)) [double] 2))).node =
      .which (.calc (.gt (.col 0) (.lit 4)) [double] 2) := by decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression :
    MultiRoot.step Rules.Materialization.partialCalc original = expected ∧
    expected.validate sources = some [[.number], [.number], [.number], [.number]] ∧
    original.validate sources = some [[.number], [.number], [.number], [.number]] := by decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == expected else r.plan == original
  let costOK := if enabled then r.cost < opt.objective original
                else r.cost == opt.objective original
  return shape && costOK &&
    r.plan.validate (request strategy enabled).sources ==
      some [[.number], [.number], [.number], [.number]] &&
    r.execute data .interpreted == [expectedRows, data "items", expectedRows] &&
    r.execute data .jit == [expectedRows, data "items", expectedRows]

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/-- Non-vacuous control: a query whose only root is a projection has nothing to split, so even with
    the rule enabled the plan is unchanged. -/
#guard Id.run do
  let q : OptimizationRequest :=
    { plan := ⟨[.project [.col 0] 0, .tableSpool 0, item], [0, 2, 0]⟩, sources, strategy := .exact, disabled := [] }
  let some r := opt.optimize q | return false
  return r.plan == q.plan && r.execute data .interpreted == [[[1], [.null], [4], [4], [5]], data "items",
    [[1], [.null], [4], [4], [5]]]]

/-- Near miss: a non-materialized `.filter` is never rewritten to a spool read. -/
#guard (Rules.Materialization.partialCalc.apply (fun _ => none)
    (.calc (.gt (.col 0) (.lit 4)) [double] 2)).node ==
    .calc (.gt (.col 0) (.lit 4)) [double] 2

def evidence : Evidence :=
  ⟨"mat.partial", ``Rules.Materialization.partialCalcRule, ``sound, ``Optimizer.optimize, ``regression,
   "Partial materialization: residual projection over a spooled, pre-joined sink shared by repeated roots"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.MatPartial
