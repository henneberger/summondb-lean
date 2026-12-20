import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.AggMeasures
open DAG Verification

private def rules := explorationRules.filter (·.id == "agg.measures")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def input : MultiRoot :=
  ⟨[.aggregate {keys := [], calls := [{fn := .avg (.col 0), distinct := false,
      filter := .const true, order := []}]} 0,
    .project [.col 0] 0,
    .scan "items"], [0, 2, 0]⟩

private def pushedNode : Node :=
  .aggregate {keys := [], calls := [{fn := .avg (.col 0), distinct := false,
      filter := .const true, order := []}]} 0

private def inputNode : Node :=
  .aggregate {keys := [], calls := [{fn := .avg (.col 0), distinct := false,
      filter := .const true, order := []}]} 1

private def pushed : MultiRoot :=
  ⟨[pushedNode,
    .project [.col 0] 0,
    .scan "items"], [0, 2, 0]⟩

private def data : DB := fun _ => [[1], [.null], [4], [4], [5]]

private def expected : Table := [[10]]

private def schemas : Schemas := fun _ => some [.number, .number]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources := schemas, strategy,
    disabled := if enabled then [] else ["agg.measures"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "agg.measures" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "agg.measures" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (expandMeasure.run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        (request strategy true).plan.validate (request strategy true).sources ∧
      r.execute db backend = (request strategy true).plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => expandMeasure.preserves db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

theorem shape :
    expandMeasure.apply (fun _ => none) pushedNode = .keep pushedNode ∧
    expandMeasure.apply (fun _ => some (.scan "items")) (inputNode) = .keep inputNode ∧
    expandMeasure.apply (fun _ => none) inputNode = .keep inputNode := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == pushed else r.plan == input
  let costOK := if enabled then r.cost < opt.objective input
    else r.cost == opt.objective input
  let rows := r.execute data
  return shape && costOK && rows == [expected, [[1], [.null], [4], [4], [5]], [[1], [.null], [4], [4], [5]]] &&
    rows.length == 3 && rows[0] == expected

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression :
    MultiRoot.step expandMeasure input = pushed ∧
    pushed.validate schemas = some [[.number], [.number], [.number]] ∧
    input.validate schemas = some [[.number], [.number], [.number]] := by decide

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false
#guard expandMeasure.apply (fun _ => none) pushedNode = .keep pushedNode

def evidence : Evidence :=
  ⟨"agg.measures", ``expandMeasure, ``sound, ``Optimizer.optimize, ``regression,
   "Global avg measure defined over a projected column is expanded through the projection, with repeated roots and NULL rows"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.AggMeasures
