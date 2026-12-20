import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.PredPushdownWindow

open DAG Verification

/-! ### `pred.pushdown-window`

Registered in `DAG.explorationRules` as

```
.ofExpansion ⟨"pred.pushdown-window", "predicate", [.explore], 24,
   fun | .filter .. => true | _ => false⟩ filterWindow
```

`DAG.filterWindow` rewrites `filter p (window w i)` into `window w (filter p i)` when the
predicate reads only the leading `PARTITION BY` columns, the `PARTITION BY` columns are a
prefix of the input row, and the input row width is statically known.  The prerequisite
`Window.pushdown` proves the operator-level law: filtering a partition's rows then running the
window equals running the window then filtering.  Relocating the filter below the window drops
whole partitions before any window function runs, which is exactly the documented validity
condition "the filter must preserve all rows of each surviving partition for every affected
window". -/

private def rules := explorationRules.filter (·.id == "pred.pushdown-window")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

/-- `PARTITION BY col 0`, ordered descending on `col 1`. -/
private def w : Window :=
  { partitionBy := [0], order := [{ col := 1, descending := true }], functions := [.rowNumber] }

private def wOffset : Window :=
  { partitionBy := [1], order := [{ col := 0, descending := true }], functions := [.rowNumber] }

private def src : Schemas := fun _ => some [.number, .number]

/-- Group 1 survives, group 2 is dropped whole, `NULL` is a partition of its own, and one row of
    group 1 is a duplicate. -/
private def tbl : Table :=
  [[1, 1], [1, 2], [.null, 1], [2, 1], [2, 3], [1, 1]]

private def db : DB := fun _ => tbl

/-- Reads only the leading `PARTITION BY` column. -/
private def pOk : Pred := .eq (.col 0) (.lit (Cell.num 1))

/-- Reads column 1, beyond the `PARTITION BY` prefix: pushdown must be refused. -/
private def pBadCol : Pred := .eq (.col 1) (.lit (Cell.num 1))

/-- A `.project` node gives `rowWidthProperty` a static input row width of 2 above `.scan "t"`. -/
private def tail : Graph := [.window w 0, .project [.col 0, .col 1] 0, .scan "t"]

private def input : Graph := .filter pOk 0 :: tail

private def pushed : Graph := [.window w 0, .filter pOk 0, .project [.col 0, .col 1] 0, .scan "t"]

/-- Independent expected output for `eval db input`: the surviving partition ordered by
    `col 1` descending, with row numbers 1, 2, and 3 (the duplicate row is kept). -/
private def expected : Table := [[1, 2, 1], [1, 1, 2], [1, 1, 3]]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := ⟨input, [0, 1, 0]⟩, sources := src, strategy,
    disabled := if enabled then [] else ["pred.pushdown-window"] }

/-- The static precondition `filterWindow` checks for this fixture: width 2, prefix key list,
    predicate bounded below the partition-key count. -/
private def guardOk : Bool :=
  decide (w.partitionBy.length ≤ 2) && decide (w.partitionBy = List.range w.partitionBy.length) &&
    predColsBelow w.partitionBy.length pOk

#guard guardOk
#guard predColsBelow 1 pOk
#guard !predColsBelow 1 pBadCol
#guard decide (wOffset.partitionBy = List.range 1) == false

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "pred.pushdown-window" ∈ standardRegistry.rules.map (·.id) := by decide

/-- The rule is the identity on graphs without a filter, so registration cannot change them. -/
theorem no_filter_untouched (g : Graph) (n : Node) (hn : n matches .filter .. → False) :
    filterWindow.apply g n = .keep n := by
  cases n <;> simp_all [filterWindow]

/-- The expansion's own soundness field, replayed for the concrete fixture. -/
theorem filter_sound (n : Node) (g : Graph) (db : DB) :
    (filterWindow.apply g n).result db g = n.exec db (read (tables db g)) :=
  filterWindow.sound db g n

/-- Operator-level law behind the rule. -/
theorem pushdown_law (s : Window) (p : Pred) (t : Table) (width : Nat)
    (hwidth : ∀ r ∈ t, r.length = width)
    (hw : s.partitionBy.length ≤ width)
    (hr : s.partitionBy = List.range s.partitionBy.length)
    (hp : predColsBelow s.partitionBy.length p) :
    s.run (t.filter (test p)) = (s.run t).filter (test p) :=
  Window.pushdown s p t width hwidth hw hr hp

theorem sound :
    "pred.pushdown-window" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (n : Node) (g : Graph) (db : DB),
        (filterWindow.apply g n).result db g = n.exec db (read (tables db g))) ∧
    ∀ (_db : DB) (_g : Graph), w.run (tbl.filter (test pOk)) = (w.run tbl).filter (test pOk) := by
  refine ⟨registered, filter_sound, ?_⟩
  intro _ _
  exact pushdown_law w pOk tbl 2 (fun r hr => by
      simp [tbl] at hr
      rcases hr with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl)
    (by decide) (by decide) (by decide)

theorem regression :
    MultiRoot.validate src ⟨pushed, [0, 1, 0]⟩ =
      some [[.number, .number, .number], [.number, .number], [.number, .number, .number]] ∧
    filterWindow.apply tail (.filter pOk 0) = ⟨[.window w 0, .filter pOk 1], 0⟩ := by
  refine ⟨by decide, ?_⟩
  simp [filterWindow, tail, w, pOk, prior, DAG.read, tabulate, rowWidthProperty, predColsBelow,
    exprColsBelow, Node.shift, Node.mapRefs, List.range, List.range.loop]

#guard eval db pushed == expected
#guard eval db input == expected
#guard (Window.run w tbl).length == 6

/- Near misses: pushdown is refused for a predicate reading outside the `PARTITION BY` prefix
   and for a `PARTITION BY` column list that is not a prefix of the row. -/
theorem refused :
    filterWindow.apply tail (.filter pBadCol 0) = .keep (.filter pBadCol 0) ∧
    filterWindow.apply [.window wOffset 0, .project [.col 0, .col 1] 0, .scan "t"]
        (.filter pOk 0) = .keep (.filter pOk 0) := by
  refine ⟨?_, ?_⟩
  · simp [filterWindow, tail, w, pBadCol, prior, DAG.read, tabulate, rowWidthProperty, predColsBelow,
      exprColsBelow, Node.shift, Node.mapRefs, List.range, List.range.loop]
  · simp [filterWindow, wOffset, pOk, prior, DAG.read, tabulate, rowWidthProperty, predColsBelow,
      exprColsBelow, Node.shift, Node.mapRefs, List.range, List.range.loop]

#guard eval db (.filter pBadCol 0 :: tail) == [[1, 1, 2], [1, 1, 3], [.null, 1, 1], [2, 1, 2]]

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let baseline := opt.objective ⟨input, [0, 1, 0]⟩
  let costOK := if enabled then r.cost ≤ baseline else r.cost == baseline
  let rows := r.execute db
  let values := rows == [expected, Window.run w tbl, expected]
  let schemas : List Schema :=
    [[.number, .number, .number], [.number, .number, .number], [.number, .number, .number]]
  let typed := rows.length == schemas.length &&
    (rows.zip schemas).all fun (t, s) =>
      t.all fun row => row.length == s.length &&
        (row.zip s).all fun (c, ty) => match c, ty with
          | .null, _ => true
          | .num _, .number => true
          | _, _ => false
  return costOK && values && typed

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/- Empty data and the NULL partition behave: partitioning never invents rows. -/
#guard (Window.run w []).length == 0
#guard ((tbl.filter (test (.isNull (.col 0)))).length == 1)
#guard ((tbl.filter (test (.isNull (.col 0)))).map (fun r => Window.run w [r] |>.length) == [1])

def evidence : Evidence :=
  ⟨"pred.pushdown-window", ``filterWindow, ``sound, ``Optimizer.optimize, ``regression,
   "Filter on PARTITION BY keys pushed below a window over a shared scan with repeated roots, NULL partitions and duplicate rows"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.PredPushdownWindow
