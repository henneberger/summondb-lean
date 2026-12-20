import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.ColFilterDecomposeExpr
open DAG Verification

private def rules := explorationRules.filter (·.id == "col.filter-decompose-expr")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number]

private def input : MultiRoot :=
  ⟨[.filter (.and (.eq (.coalesce (.col 0) (.col 1)) (.lit 3))
                     (.eq (.concat (.col 2) (.col 3)) (.lit 3))),
    .scan "events"], [0, 2]⟩

private def expected : MultiRoot :=
  ⟨[.filter (.and (.or (.eq (.col 0) (.lit 3))
                         (.and (.isNull (.col 0)) (.eq (.col 1) (.lit 3))))
                    (.and (.eq (.col 2) (.lit 3)) (.eq (.col 3) (.lit 3)))),
    .scan "events"], [0, 2]⟩

private def data : DB := fun _ => [[3], [.null], [3], [3], [7]]

private def witness : Table := [[3], [.null], [3], [3], [7]]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["col.filter-decompose-expr"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "col.filter-decompose-expr" ∈ standardRegistry.rules.map (·.id) := by
  decide

theorem decomposeShape : filterDecomposeExpr.match? (.eq (.coalesce (.col 0) (.col 1)) (.lit 3)) =
    some (.or (.eq (.col 0) (.lit 3))
      (and (.isNull (.col 0)) (.eq (.col 1) (.lit 3)))) ∧
    filterDecomposeExpr.match? (.eq (.concat (.col 2) (.col 3)) (.lit 3)) =
      some (.and (.eq (.col 2) (.lit 3)) (.eq (.col 3) (.lit 3))) := by
  decide

theorem nonMatch : filterDecomposeExpr.match? (.eq (.col 0) (.lit 3)) = none := by decide

theorem sound :
    "col.filter-decompose-expr" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (decomposeExpr.run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => decomposeExpr.preserves db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == expected else r.plan == input
  let baseline := opt.objective input
  let costOK := if enabled then r.cost < baseline else r.cost == baseline
  return shape && costOK &&
    r.execute data == [witness, data "events", witness] &&
    r.plan.validate (request strategy enabled).sources ==
      some [[.number, .number, .number, .number]]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression :
    MultiRoot.step decomposeExpr input = expected ∧
    expected.validate sources = some [[.number, .number, .number, .number]] ∧
    (MultiRoot.step decomposeExpr input).validate sources =
      some [[.number, .number, .number, .number]] := by decide

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

#guard filterDecomposeExpr.match? (.eq (.coalesce (.col 0)) (.lit 3)) = some (.eq (.col 0) (.lit 3))
#guard filterDecomposeExpr.match? (.eq (.col 4) (.lit 3)) = none
#guard (MultiRoot.step decomposeExpr input).eval data == input.eval data

def evidence : Evidence :=
  ⟨"col.filter-decompose-expr", ``filterDecomposeExpr.match?, ``sound, ``Optimizer.optimize,
   ``regression,
   "COALESCE/CONCAT over indexed columns decomposed to base-column predicates, NULL and duplicates"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ColFilterDecomposeExpr
