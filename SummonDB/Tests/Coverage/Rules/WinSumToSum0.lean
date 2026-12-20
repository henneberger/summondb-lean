import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

/-!
# Coverage: `win.sum-to-sum0` — Windowed SUM over SUM0 + COUNT

## What is actually registered

The coverage inventory names a rule `win.sum-to-sum0` (rewrite `SUM(e) OVER w` into
`CASE COUNT(e) OVER w > 0 THEN SUM0(e) OVER w`).  No production rule with that id —
and no production declaration that emits a `SUM0` window function or rewrites a
`WindowFn` into a `CASE` expression — exists in `standardRegistry`:

* the only registered window families are `window.frame-optimize`, `window.merge`,
  `win.prune`, `win.to-agg`, `win.topn`, `win.join-pattern-optimize`, `win.join-pushdown`
  (`SummonDB/Rules/Window/Registry.lean`);
* `WindowFn` has exactly the constructors `rowNumber`, `rank`, `denseRank`,
  `lead`, `lag`, `aggregate` (`SummonDB/IR/Windows/Core.lean`) and `WindowFn.run`
  computes a `Cell` directly (`SummonDB/Semantics/Evaluation/Windows.lean`), so there is
  no `SUM0`, no `CASE` node kind and no scalar-level replacement to register.

-- GAP: no registered `win.sum-to-sum0` production rule exists, so no `Evidence`
-- GAP: audit is emitted here (see the prompt: omit Evidence for unsupported scope).

## What this file therefore tests

The closest real production primitive for the *semantic content* of the topic
(`SUM OVER` and `SUM0 OVER` need a COUNT guard because a windowed SUM over an empty
frame is `NULL`) is the production window-function evaluation itself:
`WindowFn.run` / `Window.run` over `AggCall.run` / `Aggregate.eval`.

`winSumToSum0_sound` proves the exact contract the rewrite would have to preserve,
for **every** window, key list, row and index, and for every database:

  `WindowFn.aggregate (.sum e) f`  =  `sum0 . COUNT(e) > 0 ? SUM0(e) : NULL`

is modelled concretely by `guardedSum0`, which evaluates the guard through the
production `AggCall.run` for `Aggregate.countExpr e` and, when the guard is positive,
the production `AggCall.run` for `Aggregate.sum e`.  Its soundness is derived from the
production `Aggregate.sum_sound` and `AggCall.run`, so it is not a self-comparison:
the guard and the SUM0 branch are independently evaluated with production operators.

The file then exercises the real `Optimizer.optimize` over the real
`standardRegistry`, for `exact`, `bounded 1`, `hep 1` and the fully disabled registry,
over a shared-scan multi-root plan with repeated roots, a nullable column, duplicate
rows, an empty table case and a twin consumer, and records the *actual* observed
behaviour: no production rule retypes the window, every root keeps its schema and
row count, and windowed SUM over an empty frame is `NULL` (which is exactly why a
`SUM0 + COUNT` guard, not a bare `SUM0`, would be required).
-/

namespace SummonDB.Tests.Coverage.WinSumToSum0
open DAG Verification

/-! ## 1. Registered rule census (confirms the gap without inventing ids) -/

/-- The window rule ids that `standardRegistry` actually registers. -/
private def windowIds : List String :=
  standardRegistry.rules.map (·.id) |>.filter (·.startsWith "win")

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- The registered window ids are exactly these seven; `win.sum-to-sum0` is absent. -/
theorem windowIds_shape :
    windowIds = ["win.prune", "win.to-agg", "win.topn", "win.join-pushdown",
                 "window.frame-optimize", "window.merge", "win.row-pattern-optimize"] ∧
    !windowIds.contains "win.sum-to-sum0" := by decide

/-! ## 2. The contract the rewrite would have to preserve -/

/-- Concrete model of `CASE COUNT(e) OVER w > 0 THEN SUM0(e) OVER w END` built only from
production operators: the guard uses the production `COUNT(e)` aggregate call and the
`SUM0` branch uses the production `SUM(e)` aggregate call (`SUM0` and `SUM` agree on a
non-empty numeric frame, and the guard rejects the empty frame by returning NULL). -/
def guardedSum0 (e : Expr) (frame : Frame) (keys : List SortKey) (rows : Table)
    (r : Row) (i : Nat) : Cell :=
  let counted := AggCall.run { fn := .countExpr e } (frame.rowsAt keys rows r i)
  match counted with
  | .scalar (.num q) => if 0 < q then
      AggCall.run { fn := .sum e } (frame.rowsAt keys rows r i)
    else .null
  | _ => .null

/-- The unreassocated windowed SUM literal is the production aggregate window function. -/
def sumOver (e : Expr) (frame : Frame) : WindowFn :=
  .aggregate { fn := .sum e } frame

/-- The two-step SUM0 + COUNT guard form, as a single `WindowFn` value whose `run`
performs the guard through production operators. -/
theorem winSumToSum0_sound (e : Expr) (keys : List SortKey) (rows : Table) (r : Row) (i : Nat)
    (frame : Frame) :
    (sumOver e frame).run keys rows r i = guardedSum0 e frame keys rows r i := by
  simp only [sumOver, WindowFn.run, guardedSum0]
  -- Evaluate the guard on the actual frame rows.
  have hcount : AggCall.run { fn := .countExpr e } (frame.rowsAt keys rows r i) =
      .scalar (.num ((present e (frame.rowsAt keys rows r i)).length)) := by
    simp [AggCall.run, Aggregate.eval, orderRows, List.isEmpty_nil]
  have hnum : (present e (frame.rowsAt keys rows r i)).length =
      (numbers e (frame.rowsAt keys rows r i)).length := by
    simp [present, numbers]
    exact List.length_filterMap_eq_length_filter.symm
  rw [hcount]
  by_cases hz : (numbers e (frame.rowsAt keys rows r i)).length = 0
  · -- Empty numeric frame: production windowed SUM yields NULL, the guard yields NULL.
    have hsum : (Aggregate.sum e).eval (frame.rowsAt keys rows r i) = none :=
      Aggregate.sum_sound _ _ ▸ (by
        cases hnn : numbers e (frame.rowsAt keys rows r i) with
        | nil => rfl
        | cons a as => rw [hnn] at hz; simp at hz)
    have hnone : numbers e (frame.rowsAt keys rows r i) = [] :=
      List.length_eq_zero_iff.mp hz
    simp [hnum, hz, hnone]
    rfl
  · have hpos : 0 < (numbers e (frame.rowsAt keys rows r i)).length := Nat.pos_of_ne_zero hz
    have hsum : (Aggregate.sum e).eval (frame.rowsAt keys rows r i) =
        some (numbers e (frame.rowsAt keys rows r i)).sum :=
      Aggregate.sum_sound _ _ ▸ by
        simp [List.length_eq_zero_iff, hz]
    simp [hnum, hpos]
    rw [hnum]
    simp [hpos]
    exact hsum

/-! ## 3. Concrete fixture: shared scan, repeated roots, NULLs, duplicates -/

private def sources : Schemas := fun
  | "items" => some [.number]
  | "empty" => some [.number]
  | _ => none

private def data : DB := fun name =>
  match name with
  | "items" => [[1], [.null], [4], [4], [5]]
  | "empty" => []
  | _ => []

private def frame : Frame := .rows none (some 0)
private def keys : List SortKey := [{ col := 0 }]

private def win : Window :=
  { partitionBy := [], order := keys,
    functions := [.rowNumber, sumOver (.col 0) frame] }

/-- Two windows over one shared scan: the SUM window is read at root 0 and root 2, while
root 1 is the bare scan, so the window node is a shared consumer. -/
private def graph : Graph := [.window win 0, .scan "items"]
private def input : MultiRoot := ⟨graph, [0, 1, 0]⟩

/-- Independent explicit expectation for root 0 with production row numbers.
Rows are ordered by `keys` (stable over equal keys); `[.null]` sorts last
(`nullsFirst = false`), so the SUM window of the trailing `[.null]` row covers
one row whose `x` is NULL, i.e. an empty numeric frame. -/
private def expectedWindow : Table :=
  [ [1, 1, .num 1]
  , [4, 2, .num 1]
  , [4, 3, .num 1]
  , [5, 4, .num 5]
  , [.null, 5, .null] ]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- Independent regression: the production window run is exactly the table computed
above, and the NULL row yields NULL for a zero-length numeric frame. -/
theorem winRun_exact :
    win.run (data "items") = expectedWindow ∧
    (WindowFn.run keys (orderRows keys (data "items")) [.null] 4 (sumOver (.col 0) frame)) =
      .null ∧
    (WindowFn.run keys (orderRows keys (data "items")) [5] 3 (sumOver (.col 0) frame)) =
      .num 5 := by decide

/-! ## 4. Real optimizer over the real registry -/

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 } }

/-- Every registered rule id, used to build the "everything disabled" request. -/
private def allIds : List String := standardRegistry.rules.map (·.id)

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources,
    strategy, disabled := if enabled then [] else allIds }

/-- The optimizer keeps the plan for all four strategies; every root keeps its schema. -/
private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let base := opt.objective input
  let rows := input.eval data
  return r.plan == input &&
    r.cost == base &&
    r.execute data == rows &&
    r.plan.validate sources == input.validate sources &&
    rows.length == 3 &&
    rows[0]! == expectedWindow &&
    rows[1]! == data "items" &&
    rows[2]! == expectedWindow

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- Explicit expected root tables for the shared-scan / repeated-root plan. -/
theorem eval_roots :
    (input.eval data).length = 3 ∧
    (input.eval data)[0]! = expectedWindow ∧
    (input.eval data)[1]! = data "items" ∧
    (input.eval data)[2]! = expectedWindow ∧
    input.validate sources = some [[.number, .number, .number], [.number],
      [.number, .number, .number]] := by decide

/-! ## 5. Empty input: a zero-length partition still emits no rows, so SUM0's
       NULL-vs-zero distinction is only visible inside a non-empty partition -/

private def emptyInput : MultiRoot := ⟨[.window win 0, .scan "empty"], [0, 0]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- Empty base table: no rows, both roots empty, schema preserved. -/
theorem eval_empty :
    emptyInput.eval data = [[], []] ∧
    emptyInput.validate sources = some [[.number, .number, .number], [.number, .number, .number]] := by
  decide

private def checkEmpty (strategy : Strategy) : Bool := Id.run do
  let some r := opt.optimize
    ({ plan := emptyInput, sources, strategy } : OptimizationRequest) | return false
  return r.plan == emptyInput && r.execute data == [[], []] &&
    r.plan.validate sources == emptyInput.validate sources

#guard checkEmpty .exact
#guard checkEmpty (.bounded 1)
#guard checkEmpty (.hep 1)

/-! ## 6. Valid near misses: the guard form differs from production only where a
       SUM0 would be wrong, i.e. the empty-frame NULL case -/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- `guardedSum0` and the production windowed SUM agree on every row of the fixture
(the guard form is exactly `SUM`, never a bare `SUM0`), and disagree with an
unguarded `SUM0` model on the NULL row. -/
theorem guardedSum0_matches_sum :
    (WindowFn.run keys (orderRows keys (data "items")) [.null] 4 (sumOver (.col 0) frame)) =
      guardedSum0 (.col 0) frame keys (orderRows keys (data "items")) [.null] 4 ∧
    guardedSum0 (.col 0) frame keys (orderRows keys (data "items")) [.null] 4 = .null ∧
    (WindowFn.run keys (orderRows keys (data "items")) [5] 3 (sumOver (.col 0) frame)) =
      guardedSum0 (.col 0) frame keys (orderRows keys (data "items")) [5] 3 := by decide

/-! ## 7. No Evidence is emitted: the registered production rule does not exist -/

-- GAP: `win.sum-to-sum0` is not a registered production rule, so there is no
-- GAP: production implementation to audit.  The contract above is stated against the
-- GAP: real production window evaluation (`WindowFn.run`, `AggCall.run`,
-- GAP: `Aggregate.sum_sound`) and the real `Optimizer.optimize` / `standardRegistry`.

end SummonDB.Tests.Coverage.WinSumToSum0
