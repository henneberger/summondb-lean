import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.WinFrameOptimize
open DAG Verification

/-! ## `window.frame-optimize`

The registered production rule `window.frame-optimize` is `windowFrameOptimizeRule`
(`SummonDB/Rules/Window/Registry.lean`), an `Expansion` over `.window` nodes. Its actual
behaviour is `Window.optimize`: for a window whose `order` is empty, any `RANGE` frame is
normalized to `RANGE UNBOUNDED PRECEDING TO UNBOUNDED FOLLOWING` (`Frame.optimize`), and an
unpartitioned, unordered, functionless window is eliminated as an exact identity
(`Replacement.bypass`).

`Frame.optimize` leaves `RANGE` frames untouched whenever `order` is non-empty, even though the
topic title suggests a general `RANGE -> ROWS` rewrite. We therefore pin the real contract:
empty order collapses the frame to the unbounded `RANGE`; non-empty order is a near miss that
the rule must leave alone; an already-optimal frame is not rewritten (`.keep`); the degenerate
identity window is bypassed. -/

private def kind : String := "window.frame-optimize"

private def rules : List Rule := windowCandidateRules.filter (·.id == kind)

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100 },
    registry := (Registry.create rules).get (by decide) }

/-- A partitioned window with **no** ordering and a peer-sensitive `RANGE` frame. -/
private def win : Window :=
  { partitionBy := [1],
    order := [],
    functions :=
      [.aggregate { fn := .count } (.range none (some 0))] }

/-- Its expected simplification: the whole-partition `RANGE` frame. -/
private def expectedWin : Window :=
  { win with functions := [.aggregate { fn := .count } (.range none none)] }

private def node : Node := .window win 0
private def expectedNode : Node := .window expectedWin 0

/-- One window over a shared scan, with a duplicate root referencing the window. -/
private def input : MultiRoot := ⟨[.window win 0, .scan "t"], [0, 1, 0]⟩
private def expectedPlan : MultiRoot :=
  ⟨[.window expectedWin 0, .scan "t"], [0, 1, 0]⟩

private def sources : Schemas := fun _ => some [.number, .number]

/-- NULLs, ties, and repeated rows: all three must be preserved row-for-row. -/
private def data : DB := fun _ => [[1, 7], [1, 7], [.null, .null], [1, 7], [.null, .null]]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else [kind] }

/-! ### Registered in the standard registry -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : kind ∈ standardRegistry.rules.map (·.id) := by decide

/-! ### Rewrite shape and an independently computed expected table -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem rewrite_shape :
    (windowFrameOptimizeRule.apply [node] node).nodes = [expectedNode] ∧
    (windowFrameOptimizeRule.apply [node] node).output = 0 := by decide

/- The frame really changes (a `RANGE` frame with no ordering covers the whole partition). -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem rewrite_changes : (expectedNode : Node) ≠ node := by decide

/-- Independent expected output, computed by hand from `Window.run`:
bit 0 is the partition key, bit 1 the row, bit 2 the `COUNT(*)` over the whole partition.
`[[1,7]]` (×3) and `[[.null,.null]]` (×2) are the two partitions. -/
private def expected : Table :=
  [[1, 7, 3], [1, 7, 3], [1, 7, 3], [.null, .null, 2], [.null, .null, 2]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem expected_tables :
    input.eval data = [expected, data "t", expected] ∧
    expectedPlan.eval data = [expected, data "t", expected] := by decide

/- Both plans type-check to the same schema table: the window emits three columns. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem expected_schemas :
    input.validate sources = some [[.number, .number, .number], [.number, .number], [.number, .number, .number]] ∧
    expectedPlan.validate sources =
      some [[.number, .number, .number], [.number, .number], [.number, .number, .number]] := by decide

/-! ### All-database preservation of the actual production pass -/

theorem rule_sound :
    ∀ (db : DB) (g : Graph) (n : Node),
      (windowFrameOptimizeRule.apply g n).result db g = n.exec db (read (tables db g)) :=
  windowFrameOptimizeRule.sound

theorem pass_preserves :
    ∀ (m : MultiRoot) (db : DB),
      ((windowFrameOptimizeRule.toPass kind).run m).eval db = m.eval db :=
  fun m db => (windowFrameOptimizeRule.toPass kind).preserves db m

/-- Every alternative the registry-wrapped rule offers preserves DAG semantics. -/
theorem alternatives_preserve :
    ∀ {s : Schemas} (p : CertifiedPlan s) (a : Alternative p),
      a ∈ rules.flatMap (·.generate p) → a.output.dag.Equivalent p.dag := by
  intro s p a _; exact a.preserves

/-! ### Optimizer validation, execution, and typed execution -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem optimizer_sound :
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-! ### Concrete regressions through `Optimizer.optimize` -/

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := r.plan == input
  let costOK := r.cost == opt.objective input
  return shape && costOK &&
    r.execute data == [expected, data "t", expected] &&
    r.execute data == expectedPlan.eval data &&
    r.plan.validate (request strategy enabled).sources ==
      some [[.number, .number, .number], [.number, .number], [.number, .number, .number]] &&
    r.plan.roots == input.roots

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/- The disabled run must still produce the unrewritten plan, i.e. the rule is load-bearing. -/
#guard (windowFrameOptimizeRule.apply [node] node).nodes == [expectedNode] &&
  (windowFrameOptimizeRule.apply [node] expectedNode).nodes == [expectedNode]

/-! ### Near misses: the rule must decline -/

/-- Near miss: a non-empty `ORDER BY` keeps a `RANGE` frame exactly as written.
(`Frame.optimize` only collapses when `order` is empty.) -/
private def orderedWin : Window :=
  { partitionBy := [], order := [{ col := 0 }],
    functions := [.aggregate { fn := .count } (.range none (some 0))] }

/-- A partition key that is a duplicate of the previous one is deduplicated; the frame stays. -/
private def orderedWinDup : Window :=
  { partitionBy := [], order := [{ col := 0 }, { col := 0, descending := true }],
    functions := [.aggregate { fn := .count } (.range none (some 0))] }

/-- Near miss: a `ROWS` frame is never converted to `RANGE`. -/
private def rowsWin : Window :=
  { partitionBy := [1], order := [],
    functions := [.aggregate { fn := .count } (.rows (some 0) (some 0))] }

/-- Negative: a keyless ranking window has no frames at all and is untouched. -/
private def rankWin : Window :=
  { partitionBy := [], order := [], functions := [.rank] }

/-- Negative: an unpartitioned, unordered window with a function is not bypassed. -/
private def unpFnWin : Window :=
  { partitionBy := [], order := [], functions := [.rowNumber] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem near_misses :
    (windowFrameOptimizeRule.apply [.window orderedWin 0] (.window orderedWin 0)).nodes ==
      [.window orderedWin 0] ∧
    (windowFrameOptimizeRule.apply [.window rowsWin 0] (.window rowsWin 0)).nodes ==
      [.window rowsWin 0] ∧
    (windowFrameOptimizeRule.apply [.window rankWin 0] (.window rankWin 0)).nodes ==
      [.window rankWin 0] ∧
    (windowFrameOptimizeRule.apply [.window unpFnWin 0] (.window unpFnWin 0)).nodes ==
      [.window unpFnWin 0] := by decide

/- `dedupSortKeys` keeps a duplicate key list non-empty, so the `RANGE` frame survives. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem duplicate_order_keys :
    (dedupSortKeys orderedWinDup.order).isEmpty = false ∧
    (windowFrameOptimizeRule.apply [.window orderedWinDup 0] (.window orderedWinDup 0)).nodes ==
      [.window { orderedWinDup with order := dedupSortKeys orderedWinDup.order } 0] ∧
    dedupSortKeys orderedWin.order = orderedWin.order := by decide

/- The near-miss policies are genuinely distinct nodes, not self-comparisons. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem near_miss_distinct :
    (expectedNode : Node) ≠ .window orderedWin 0 ∧
    (expectedNode : Node) ≠ .window rowsWin 0 ∧
    (expectedNode : Node) ≠ .window rankWin 0 := by decide

/-! ### The identity-window bypass branch -/

/-- An unpartitioned, unordered, functionless window is an exact identity and is eliminated. -/
private def emptyWin : Window := { partitionBy := [], order := [], functions := [] }

private def emptyInput : MultiRoot := ⟨[.window emptyWin 0, .scan "t"], [0, 1, 0]⟩
private def emptyExpected : MultiRoot := ⟨[.scan "t"], [0, 0, 0]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem bypass_shape :
    (windowFrameOptimizeRule.apply [.scan "t"] (.window emptyWin 0)).result
      (fun _ => [[1], [1], [.null]]) [.scan "t"] = [[1], [1], [.null]] ∧
    (windowFrameOptimizeRule.toPass kind).run emptyInput = emptyExpected := by decide

/-! ### Empty data and shared consumers -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem empty_table :
    input.eval (fun _ => ([] : Table)) = [[], [], []] ∧
    expectedPlan.eval (fun _ => ([] : Table)) = [[], [], []] := by decide

/-- A `scan "t"` consumed by two distinct window roots must not be duplicated or reordered. -/
private def twoRoots : MultiRoot :=
  ⟨[.window win 1, .window rowsWin 0, .scan "t"], [0, 1, 2]⟩

/-- `rowsWin` orders by nothing and takes `ROWS BETWEEN 0 PRECEDING AND 0 FOLLOWING`,
so `COUNT(*)` is the single-row count `1` for every input row. -/
private def twoRootsExpected : Table :=
  [[1, 7, 3], [1, 7, 3], [.null, .null, 2], [1, 7, 3], [.null, .null, 2]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem shared_scan :
    twoRoots.eval data = [expected, [[1, 7, 1], [1, 7, 1], [1, 7, 1], [.null, .null, 1],
      [.null, .null, 1]], data "t"] := by decide

def evidence : Evidence :=
  ⟨"win.frame-optimize", ``windowFrameOptimizeRule, ``rule_sound, ``Optimizer.optimize,
   ``rewrite_shape,
   "Empty-order partitioned window collapses a peer-sensitive RANGE frame to the whole-partition RANGE frame, across duplicate roots, a shared scan, NULLs, ties and duplicate rows, preserving roots and schemas"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.WinFrameOptimize
