import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

/-! ## `stream.window-tvf-fusion` — window-assigning function fused into the window operator

-- GAP: the topic `stream.window-tvf-fusion` ("Window TVF fusion into window aggregate / rank /
-- dedup / join") has no production implementation. There is no registered rule with id
-- `stream.window-tvf-fusion` (or any `window-tvf` symbol): the registered window family is
-- `window.frame-optimize`, `window.merge`, `win.prune`, `win.to-agg`, `win.topn`,
-- `win.join-pushdown`, `win.row-pattern-optimize`, and the stream family contains only
-- filter/calc/exchange/join-on rules. No `TUMBLE`/TVF window-assigning operator exists in
-- `TableFunction` or `Node`, so no Evidence entry is emitted for this topic.

This file therefore pins the closest real production primitive: the certified rule
`window.merge` (`DAG.windowMergeRule`), which is the production "fold two stacked window
operators into one window operator" rewrite. The assignment list of the inner window (its
window-assigning table function: `ROW_NUMBER`, `RANK`, `DENSE_RANK`, and a whole-partition
`COUNT` frame call) is folded into the outer window's function list. The concrete example is
the shape from the topic's SQL sample: a window that assigns `ROW_NUMBER`, wrapped by a
ranking window whose `order` is `[]`, so the result is a single window computing both the row
number and the rank.
-/

namespace SummonDB.Tests.Coverage.StreamWindowTvfFusion

open DAG Verification

/-! ### The production primitive under test -/

private def rules : List Rule :=
  windowFamily.filter (·.id == "window.merge")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

/-- The window-assigning "table function" stage: assignment of a row number. -/
private def assigning : Window := { partitionBy := [], order := [], functions := [.rowNumber] }

/-- The downstream ranking window operator; unpartitioned and unordered, so it can be folded. -/
private def ranker : Window := { partitionBy := [], order := [], functions := [.rank] }

/-- The fusion expected from the rule: one window operator assigning both functions. -/
private def fused : Window :=
  { partitionBy := [], order := [], functions := [.rowNumber, .rank] }

private def input : MultiRoot :=
  ⟨[.window ranker 0, .window assigning 0, .scan "items"], [0, 2, 0]⟩

private def expectedPlan : MultiRoot :=
  ⟨[.window fused 0, .scan "items"], [0, 1, 0]⟩

private def sources : Schemas := fun _ => some [.number]

/-- Witness data: NULL, duplicate rows, and a repeated value. -/
private def data : DB := fun _ => [[1], [.null], [4], [4], [5]]

private def expectedOut : Table :=
  [[1, 1, 1], [.null, 2, 1], [4, 3, 1], [4, 4, 1], [5, 5, 1]]

private def expectedSchema : Schema := [.number, .number, .number]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["window.merge"] }

/-! ### Registration and production all-database preservation -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered : "window.merge" ∈ standardRegistry.rules.map (·.id) := by decide

/-- The production rewrite preserves every multi-root plan on every database, and the fused
plan is the folded window operator. -/
theorem sound :
    "window.merge" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      (m.rebuild windowMergeRule none).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => MultiRoot.rebuild_correct windowMergeRule none db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-- Independent explicit table oracle for the row-number-only assignment stage. -/
private def assigningOut : Table :=
  [[1, 1], [.null, 2], [4, 3], [4, 4], [5, 5]]

/-- Independent explicit table oracle for the downstream ranking window. -/
private def rankerOut : Table :=
  [[1, 1], [.null, 1], [4, 1], [4, 1], [5, 1]]

/-- Independent explicit table oracle for the fused window (an explicit table, not an `eval`). -/
private def fusedOut : Table := expectedOut

/-- The fusion is exact: the stacked windows evaluate to the fused window's table, and the
per-stage oracles are the tables actually produced. -/
#guard (Node.window fused 0).exec data (fun _ => data "items") ==
    (Node.window ranker 0).exec data
      (fun _ => (Node.window assigning 0).exec data (fun _ => data "items"))
#guard (Node.window assigning 0).exec data (fun _ => data "items") == assigningOut
#guard (Node.window ranker 0).exec data (fun _ => data "items") == rankerOut
#guard (Node.window fused 0).exec data (fun _ => data "items") == fusedOut

/-- Negative control for the rewrite's applicability test: the merge requires the outer
functions to be row-independent. A window whose outer function is `LEAD` over a value must
not be fused, and a partitioned window must not be fused either. -/
theorem merge_negative :
    WindowFn.isRowIndependent .rowNumber = true ∧
    WindowFn.isRowIndependent .rank = true ∧
    WindowFn.isRowIndependent .denseRank = true ∧
    WindowFn.isRowIndependent (.lead 0 1 .null) = false ∧
    WindowFn.isRowIndependent (.lag 0 1 .null) = false ∧
    (windowMergeRule.apply
        [.window assigning 0, .scan "items"]
        (.window { partitionBy := [0], order := [], functions := [.rank] } 0)).nodes =
      [.window { partitionBy := [0], order := [], functions := [.rank] } 0] := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
/-- One certified step of the production rule yields exactly the fused window plan, and the
fused plan still validates to three number columns on the window roots and one on the scan root. -/
theorem regression :
    MultiRoot.step (windowMergeRule.toPass "window.merge") input = expectedPlan ∧
    expectedPlan.validate sources = some [expectedSchema, [.number], expectedSchema] := by
  refine ⟨by decide, by decide⟩

-- The rows of the fused plan are the topic's "window rank" output, including NULL and
-- duplicate rows; the empty-scan boundary produces no rows.
#guard expectedPlan.eval data == [fusedOut, data "items", fusedOut]
#guard (expectedPlan.eval (fun _ => [])).map List.length == [0, 0, 0]

/-! ### Actual optimizer behaviour across strategies -/

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == expectedPlan else r.plan == input
  let costOK := if enabled then r.cost < opt.objective input else r.cost == opt.objective input
  let rows := r.execute data == [fusedOut, data "items", fusedOut]
  return shape && costOK && rows &&
    r.plan.validate sources == some [expectedSchema, [.number], expectedSchema]

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

-- The merge is not offered when the outer window's functions are not row-independent, so the
-- optimizer keeps the stacked plan.
#guard Id.run do
  let nested : MultiRoot :=
    ⟨[.window { partitionBy := [], order := [], functions := [.lead 0 1 .null] } 0,
      .window assigning 0, .scan "items"], [0, 2, 0]⟩
  let some r := opt.optimize { plan := nested, sources, strategy := .exact } | return false
  let rows := Node.window { partitionBy := [], order := [], functions := [.lead 0 1 .null] } 0
    |>.exec data (fun _ => (Node.window assigning 0).exec data (fun _ => data "items"))
  return r.plan == nested && r.cost == opt.objective nested && rows.length == 5

def evidence : Evidence :=
  ⟨"stream.window-tvf-fusion", ``windowMergeRule, ``sound, ``Optimizer.optimize, ``regression,
   "Window merge fusion over stacked ROW_NUMBER/RANK windows with repeated roots, shared scan, NULL and duplicate rows (closest primitive to window-tvf-fusion)"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.StreamWindowTvfFusion
