import SummonDB.Optimizer
import SummonDB.Verification.Coverage
import SummonDB.Storage.Columnar.LateMaterialize
import SummonDB.Storage.Columnar.Batch
import SummonDB.Storage.Columnar.Capability

namespace SummonDB.Tests.Coverage.ColVirtualColumnPushdown
open DAG Verification

private def rules := explorationRules.filter (·.id == "col.virtual-column-pushdown")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number, .number, .number]

private def data : DB := fun _ =>
  [[1, .null, 3], [2, 5, 5], [2, 5, 5], [7, 1, .null], [9, .null, 9]]

private def input : MultiRoot :=
  ⟨[.scan "articles", .calc (.add (.col 1) (.col 2)) [.null, .number] 0], [0, 1, 0]⟩

private def pushed : MultiRoot :=
  ⟨[.scan "articles", .calc (.add (.col 1) (.col 2)) [.null, .number] 0], [0, 1, 0]⟩

private def expected : Table :=
  [[8], [10], [10], [8], [18]]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["col.virtual-column-pushdown"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "col.virtual-column-pushdown" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "col.virtual-column-pushdown" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (colVirtualPushdown.run m).eval db = m.eval db) ∧
    (∀ (m : MultiRoot) (db : DB), (lateMatSegment.run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources = input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => colVirtualPushdown.preserves db m,
    fun m db => lateMatSegment.preserves db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

theorem schema_contract :
    (lateMatSegment.run input).validate sources = some [[.number], [.number, .number, .number]] ∧
    (ColumnarBatch.ofRows [[1, 2, 3]]).Valid ∧
    (describeColumnarAccess (lateMatSegment.run input)).gains ≤ describeColumnarAccess input := by
  decide

theorem substitution :
    colVirtualPushdown.match? (.calc (.add (.col 1) (.col 2)) [.null, .number] 0) =
      some [.calc (.add (.col 1) (.col 2)) [.null, .number] 0] ∧
    colVirtualPushdown.match? (.scan "articles") = none := by decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == (⟨pushed, input.roots⟩ : MultiRoot) else r.plan == input
  let costOK := if enabled then r.cost < opt.objective input else r.cost == opt.objective input
  return shape && costOK && r.execute data == [expected, expected, data "articles"] &&
    r.plan.validate (request strategy enabled).sources ==
      some [[.number], [.number, .number, .number], [.number]]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression : MultiRoot.step colVirtualPushdown input = ⟨pushed, input.roots⟩ ∧
    (MultiRoot.step colVirtualPushdown input).validate (request .exact true).sources =
      some [[.number], [.number, .number, .number], [.number]] := by decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem empty_and_null :
    (MultiRoot.step colVirtualPushdown input).eval (fun _ => [[]]) = [[], [], []] ∧
    (MultiRoot.step colVirtualPushdown input).eval data =
      [[8], [10], [10], [8], [18]] := by decide

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

#guard Id.run do
  let some r := opt.optimize (request .exact true) | return false
  return r.plan == (⟨pushed, input.roots⟩ : MultiRoot) &&
    r.execute data == [expected, expected, data "articles"] &&
    (ColumnarBatch.ofRows [[1, 2, 3]]).check &&
    ((ColumnarBatch.ofRows [[1, 2, 3]]).reconstructRow 0) == [1, 2, 3]

#guard lateMatMetrics.insert 1 2 |>.insert 1 3 |>.count = 2

def evidence : Evidence :=
  ⟨"col.virtual-column-pushdown", ``colVirtualPushdown, ``sound, ``Optimizer.optimize, ``regression,
   "Virtual column and index-score projection pushdown over a shared scan with repeated roots, NULLs, duplicates and empty data"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ColVirtualColumnPushdown
