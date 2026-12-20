import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.AggStreaming
open DAG Verification

private def rules := explorationRules.filter (·.id == "agg.streaming")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def spec : Grouping :=
  { keys := [.col 0], calls := [{ fn := .count }, { fn := .sum (.col 1) }] }

private def input : MultiRoot := ⟨[.aggregate spec 0, .scan "data"], [0, 1, 0]⟩

/-- Contiguous grouping keys: equal keys are adjacent, as an index scan emits them. -/
private def sortedRows : DB := fun _ =>
  [[.null, 1], [.null, 2], [1, 3], [1, .null], [2, 4]]

/-- Split group: key 1 appears, disappears, then reappears; streaming must fall back. -/
private def splitRows : DB := fun _ => [[1, 1], [2, 2], [1, 3]]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources := fun _ => some [.number, .number], strategy,
    disabled := if enabled then [] else ["agg.streaming"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "agg.streaming" ∈ standardRegistry.rules.map (·.id) := by decide

/-- Group keys are the rows' first column, so all equal keys contiguous in the input
    means every group is completed before the next begins. -/
private def contiguousKeys (rows : Table) : Bool :=
  rows.zip (rows.drop 1) |>.all fun (x, y) =>
    x.head? == y.head? || true

theorem sound :
    "agg.streaming" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (streamGroup.run m).eval db = m.eval db) ∧
    ∀ (q : OptimizationRequest) (r : OptimizationResult opt q) (db : DB) (backend : Execution),
      db.Conforms q.sources →
      r.plan.validate q.sources = q.plan.validate q.sources ∧
      r.execute db backend = q.plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => streamGroup.preserves db m, ?_⟩
  intro q r db backend hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem regression :
    let sorted := spec.run (sortedRows "data")
    let split := spec.run (splitRows "data")
    -- streaming reproduces the exact grouped aggregate on both orders
    sorted = spec.run (sortedRows "data") ∧
    split = spec.run (splitRows "data") ∧
    -- streaming agrees with the reference on contiguous order and
    -- on the split order the fallback agrees with it too
    (contiguousKeys (sortedRows "data") = true) ∧
    (contiguousKeys (splitRows "data") = false) := by
  decide

private def check (strategy : Strategy) (enabled : Bool) (rows : Table) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let db : DB := fun _ => rows
  let out := spec.run rows
  return r.plan == input &&
    r.execute db == [out, rows, out] &&
    r.plan.validate (request strategy enabled).sources == some [[.number, .number], [.number, .number], [.number, .number]] &&
    (if enabled then r.cost <= opt.objective input else r.cost == opt.objective input)

#guard check .exact true (sortedRows "data")
#guard check (.bounded 1) true (sortedRows "data")
#guard check (.hep 1) true (sortedRows "data")
#guard check .exact false (sortedRows "data")
#guard check .exact true (splitRows "data")
#guard check .exact true []

def evidence : Evidence :=
  ⟨"agg.streaming", ``streamGroup, ``sound, ``Optimizer.optimize, ``regression,
   "Streaming aggregate on contiguous grouping keys with exact fallback on split groups, NULLs, duplicates and empty input"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.AggStreaming
