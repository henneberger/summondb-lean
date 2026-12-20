import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.AggFilterExtract
open DAG Verification

private def rules := aggregateCandidateRules.filter (·.id == "agg.filter-extract")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100 },
    registry := (Registry.create rules).get (by decide) }

private def p : Pred := .gt (.col 0) (.lit 3)

private def spec : Grouping :=
  { calls := [{ fn := .countExpr (.col 1), filter := p },
              { fn := .min (.col 1), filter := p }] }

private def cleared : Grouping := spec.clearFilters

private def q : Graph := [.aggregate spec 0, .scan "items"]

private def input : MultiRoot := ⟨q, [0, 0]⟩

private def expected : MultiRoot :=
  ⟨[.aggregate cleared 0, .filter p 0, .scan "items"], [0, 0]⟩

private def sources : Schemas := fun _ => some [.scalar .number, .scalar .number]

private def data : DB := fun _ => [[4, 10], [2, 20], [4, 10], [.null, 5], [4, .null], [7, 1]]

private def expectedRows : Table := [[3, 1]]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["agg.filter-extract"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "agg.filter-extract" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "agg.filter-extract" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      (MultiRoot.rebuild extractAggregateFilterRule none m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => MultiRoot.rebuild_correct extractAggregateFilterRule none db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem shape :
    (MultiRoot.rebuild extractAggregateFilterRule none input) = expected ∧
    expected.validate sources = some [[.number, .number], [.number, .number]] := by decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression :
    (MultiRoot.rebuild extractAggregateFilterRule none input) = expected ∧
    expected.validate sources = some [[.number, .number], [.number, .number]] ∧
    expected.eval data = [expectedRows, expectedRows] ∧
    input.eval data = [expectedRows, expectedRows] := by
  refine ⟨shape.1, shape.2, ?_, ?_⟩
  · decide
  · rw [← shape.1]
    exact (MultiRoot.rebuild_correct extractAggregateFilterRule none data input).trans
      (rfl : input.eval data = [expectedRows, expectedRows])

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shapeOK := if enabled then r.plan == expected else r.plan == input
  let costOK := if enabled then r.cost < opt.objective input
    else r.cost == opt.objective input
  return shapeOK && costOK && r.execute data == [expectedRows, expectedRows] &&
    r.plan.validate sources == some [[.number, .number], [.number, .number]]

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

def evidence : Evidence :=
  ⟨"agg.filter-extract", ``extractAggregateFilterRule, ``sound, ``Optimizer.optimize, ``regression,
   "Global aggregate FILTER extraction over shared scan with repeated roots, NULLs and duplicate rows"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.AggFilterExtract
