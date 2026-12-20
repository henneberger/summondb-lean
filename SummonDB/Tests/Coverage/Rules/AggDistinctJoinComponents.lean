import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.AggDistinctJoinComponents
open DAG Verification

private def rules := explorationRules.filter (·.id == "agg.distinct-join-components")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number]

private def data : DB := fun name =>
  if name == "lhs" then [[1], [1], [.null], [2], [2]] else [[1], [3], [3], [.null]]

private def input : MultiRoot :=
  ⟨[.aggregate (distinctGroup 1) 0, .join .semi (.eq (.col 0) (.lit 1)) 0 1,
    .project [.col 0] 0, .scan "lhs", .scan "rhs"], [0, 4, 0, 2]⟩

private def expected : MultiRoot :=
  ⟨[.aggregate (distinctGroup 2) 0, .join .semi (.eq (.col 0) (.lit 1)) 0 1,
    .project [.col 0] 0, .scan "lhs", .aggregate (distinctGroup 1) 0,
    .project [.col 0] 0, .scan "rhs"], [0, 6, 0, 2, 1]⟩

private def lhsRows : Table := [[1], [1], [.null], [2], [2]]
private def rhsRows : Table := [[1], [3], [3], [.null]]
private def expectedLhs : Table := [[2], [1], [.null]]
private def expectedRhs : Table := [[1]]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["agg.distinct-join-components"] }

private def matchedLhs : Table :=
  [[1], [1]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered :
    "agg.distinct-join-components" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "agg.distinct-join-components" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (distinctComponents.run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => distinctComponents.preserves db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

private def shapeOK (r : OptimizationResult opt (request .exact true)) : Bool :=
  r.plan == expected && r.cost < opt.objective input

private def checkOff (strategy : Strategy) : Bool := Id.run do
  let some r := opt.optimize (request strategy false) | return false
  return r.plan == input && r.cost == opt.objective input &&
    r.execute data == [.aggregate (distinctGroup 1) 0,
      .join .semi (.eq (.col 0) (.lit 1)) 0 1,
      .project [.col 0] 0, .scan "lhs", .scan "rhs"] data &&
    r.plan.validate (request strategy false).sources == some [[.number], [.number]]

private def checkOn (strategy : Strategy) : Bool := Id.run do
  let some r := opt.optimize (request strategy true) | return false
  let joined := matchedLhs ++ (data "rhs") ++ [[1], [3], [3], [.null]]
  return r.plan == expected && r.cost < opt.objective input &&
    r.execute data == [expectedLhs, expectedRhs, joined] &&
    r.plan.validate (request strategy true).sources == some [[.number], [.number], [.number], [.number]]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem regression :
    MultiRoot.step distinctComponents input == expected ∧
    expected.eval data == [expectedLhs, expectedRhs, [expectedLhs, expectedRhs]] ∧
    input.eval data == [expectedLhs, expectedRhs,
      [expectedLhs, expectedRhs]] := by decide

#guard checkOn .exact
#guard checkOn (.bounded 1)
#guard checkOn (.hep 1)
#guard checkOff .exact
#guard checkOff (.bounded 1)
#guard checkOff (.hep 1)

def evidence : Evidence :=
  ⟨"agg.distinct-join-components", ``distinctComponents, ``sound, ``Optimizer.optimize,
   ``regression,
   "DISTINCT aggregate over a semi-join split into per-input summaries, with NULL, duplicate and empty data"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.AggDistinctJoinComponents
