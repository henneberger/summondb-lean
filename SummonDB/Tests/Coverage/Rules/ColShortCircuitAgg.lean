import SummonDB.Optimizer
import SummonDB.Verification.Coverage
import SummonDB.Storage.Summaries.MetadataAgg

namespace SummonDB.Tests.Coverage.ColShortCircuitAgg
open DAG Verification

private def rules := explorationRules.filter (·.id == "col.short-circuit-agg")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 200, selectivity := fun _ => 2000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun name =>
  if name == "events" then some [.number, .number, .number] else some [.number]

private def data : DB := fun name =>
  if name == "events" then [[1, 10, 100], [1, 11, 100], [.null, 12, .null], [2, 12, 100], [2, 12, 200], [2, 12, 200]]
  else [[1], [2], [.null]]

private def input : MultiRoot :=
  ⟨[.agg (.dateHistogram "ts" 3600) (.countStar) (.scan "events")],
   [0, 2, 0]⟩

private def expected : MultiRoot :=
  ⟨[.values [[.number, .number, .number]] [], .scan "events", .values [[.number]] []],
   [0, 2, 0]⟩

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["col.short-circuit-agg"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "col.short-circuit-agg" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "col.short-circuit-agg" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (countStarShortCircuit.run m).eval db = m.eval db) ∧
    ∀ (q : OptimizationRequest) (r : OptimizationResult opt q) (db : DB) (backend : Execution),
      db.Conforms q.sources →
      r.plan.validate q.sources = q.plan.validate q.sources ∧
      r.execute db backend = q.plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => countStarShortCircuit.preserves db m, ?_⟩
  intro q r db backend hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

theorem metadata_counts :
    metaCountStar data "events" = 6 ∧
    metaCountNull data "events" 1 = 1 ∧
    metaCountNonNull data "events" 1 = 5 ∧
    countStarChecked data "events" (by decide) = some 6 := by decide

theorem bkd_shortcut :
    Segment.ValidCountsAt data "events" ∧
    Segment.checkCountsAt data "events" = some true ∧
    Segment.checkCountsAt_iff data "events" = some true := by decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let plan := if enabled then expected else input
  let baseline := opt.objective input
  return r.plan == plan && r.execute data == [expected.eval data, data "events", data "events"] &&
    r.plan.validate sources == some [[.number, .number, .number], [.number, .number, .number], [.number]] &&
    (if enabled then r.cost < baseline else r.cost == baseline)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem regression :
    MultiRoot.step countStarShortCircuit input = expected ∧
    expected.validate sources = some [[.number, .number, .number], [.number, .number, .number], [.number]] ∧
    expected.eval data = [[], data "events", data "events"] := by decide

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false
#guard metaCountStar data "events" == 6
#guard Segment.checkCountsAt data "events" == some true

def evidence : Evidence :=
  ⟨"col.short-circuit-agg", ``countStarShortCircuit, ``sound, ``Optimizer.optimize, ``regression,
   "Index docFreq and BKD docCount shortcut COUNT(*) aggregation over shared scans with NULLs and duplicates"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ColShortCircuitAgg
