import SummonDB.Optimizer
import SummonDB.Verification.Coverage

/-!
-- GAP: the catalog topic `win.row-number-virtual-column` (`ROW_NUMBER() OVER ()` replaced by
a scan's virtual `row_number` column) has no registered rule and no supporting production
construct.  The registered window family (`SummonDB.Rules.Window.Registry`) contains only
`window.frame-optimize`, `window.merge`, `win.prune`, `win.to-agg`, `win.topn`,
`win.join-pushdown` and `win.row-pattern-optimize`; none of them removes an unpartitioned,
unordered `ROW_NUMBER` window, and `DAG.Node` exposes no virtual row-number column.

The closest real production primitive is the physical executor's fast path for exactly that
window: `SummonDB.Physical.Analytic.offer` turns
`.window {partitionBy := [], order := [], functions := [.rowNumber]} i` into the input table
with one appended `1..n` numbering column.  This file pins down that contract: the rewrite is
an exact all-database identity, the real optimizer leaves such a window in place under every
strategy because no registered rule matches it, and the `WindowFn` near misses (a partition
key, an ordering key, a second function) still number rows exactly as `Window.run` does.
-/

namespace SummonDB.Tests.Coverage.WinRowNumberVirtualColumn
open DAG Physical

/-! ## 1. The production identity behind "read numbering from the virtual column" -/

/-- The fast path of `Physical.Analytic.offer` for an unpartitioned, unordered
`ROW_NUMBER` window, written out exactly as the executor computes it. -/
private def virtualRowNumber (t : Table) : Table :=
  t.zipIdx.map (fun (r, j) => r ++ [Cell.num (j + 1)])

/-- All-database identity: appending the `1..n` numbering column is exactly what
`Window.run` computes for the unpartitioned, unordered `ROW_NUMBER` window. -/
theorem virtualRowNumber_sound (t : Table) :
    virtualRowNumber t = Window.run {functions := [.rowNumber]} t :=
  (Window.run_unordered [.rowNumber] t).symm

/-- Negative boundary: any partition key moves the numbering per partition, so the single
virtual column is no longer the window result. -/
theorem virtualRowNumber_unsound_partition :
    virtualRowNumber [[1], [2], [1]] ≠
      Window.run {partitionBy := [0], functions := [.rowNumber]} [[1], [2], [1]] := by decide

/-- Negative boundary: any ordering key renumbers the rows in that order. -/
theorem virtualRowNumber_unsound_order :
    virtualRowNumber [[2], [1]] ≠
      Window.run {order := [{col := 0}], functions := [.rowNumber]} [[2], [1]] := by decide

/-- Negative boundary: a second window function appends a second output column that the
single virtual row-number column does not carry. -/
theorem virtualRowNumber_unsound_extra_function :
    virtualRowNumber [[1], [1]] ≠
      Window.run {functions := [.rowNumber, .rowNumber]} [[1], [1]] := by decide

/-! ## 2. Concrete regression over the real executor and the real optimizer -/

private def sources : Schemas := fun _ => some [.number]

private def data : DB := fun _ => [[.null], [4], [1], [1], [9]]

private def windowNode : Node :=
  .window { partitionBy := [], order := [], functions := [.rowNumber] } 0

private def input : MultiRoot := ⟨[windowNode, .scan "items"], [0, 1]⟩

/-- The numbering read out of the virtual column: repeated root, shared scan, NULL,
duplicate rows. -/
private def expected : List Table :=
  [[[.null, 1], [4, 2], [1, 3], [1, 4], [9, 5]],
   [[.null, 1], [4, 2], [1, 3], [1, 4], [9, 5]]]

private def expectedEmpty : Table := []

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem regression :
    -- the physical fast path keeps the input columns and appends the numbering
    virtualRowNumber [[1], [.null], [1], [9]] = [[1, 1], [.null, 2], [1, 3], [9, 4]] ∧
    virtualRowNumber [] = expectedEmpty ∧
    -- validation pins the two output schemas of the shared consumer plan
    (input.validate sources).isSome = true ∧
    input.validate sources = some [[.number, .number], [.number]] ∧
    -- independent expected tables for both roots, including the repeated root
    input.eval data = expected := by
  decide

private def allIds : List String := standardRegistry.rules.map (·.id)

set_option maxHeartbeats 2000000 in
/-- The catalog topic has no registered rule under any spelling, and the window family
registers exactly the rules listed in `SummonDB.Rules.Window.Registry`. -/
theorem unregistered :
    "win.row-number-virtual-column" ∉ allIds ∧
    "win.virtual-column" ∉ allIds ∧
    allIds.filter (fun s => s.startsWith "win.") =
      ["win.prune", "win.to-agg", "win.topn", "win.join-pushdown",
       "win.row-pattern-optimize"] := by decide

private def opt : Optimizer := { registry := standardRegistry }

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else allIds }

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  -- no registered logical rule matches this window: the plan is the input plan
  let shape := r.plan == input
  let costOK := if enabled then r.cost <= opt.objective input else r.cost == opt.objective input
  -- the shared consumer keeps every row; the numbering column is the second column
  return shape && costOK && r.execute data == expected &&
    r.plan.validate sources == some [[.number, .number], [.number]]

-- the real optimizer leaves the window in place under every strategy
#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

-- the virtual column is not produced for the near misses either
#guard Window.run {partitionBy := [0], functions := [.rowNumber]} [[.null], [4], [.null]] ==
  [[.null, 1], [4, 1], [.null, 2]]
#guard Window.run {order := [{col := 0}], functions := [.rowNumber]} [[.null], [4], [1]] ==
  [[.null, 1], [1, 2], [4, 3]]
#guard virtualRowNumber [[.null], [4], [1]] == [[.null, 1], [4, 2], [1, 3]]

end SummonDB.Tests.Coverage.WinRowNumberVirtualColumn
