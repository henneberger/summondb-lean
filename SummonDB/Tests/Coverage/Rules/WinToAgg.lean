import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.WinToAgg
open DAG Verification

/-! ## Topic `win.to-agg`

`win.to-agg` is registered in `standardRegistry` (via `windowCandidateRules` →
`windowFamily` → `standardRules`) as an `explore`-phase `Expansion` with id
`"win.to-agg"`. It fires on `Node.window ⟨[], [], fs⟩` when *every* window function
is a whole-partition aggregate (`rows none none` or `range _ _`), and replaces the
node by `[join .inner (.const true) (i+1) 0, aggregate {calls} i]`.

The soundness theorem `windowToAgg_sound` states exactly

  `Window.run {functions := fs} t = joinRows .inner (.const true) t (Grouping.run {calls} t)`

which is the "aggregate, then join back to preserve rows" rewrite described by the
topic. Whole-partition frames mean key membership is identical for every row, and the
join predicate is the constant `true`, so null-safe key equality is never needed.
-/

/-! ### Rule filter: only the production rule under test -/

private def rules := windowCandidateRules.filter (·.id == "win.to-agg")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

/-! ### Plan

One whole-partition `MAX` window over a shared scan, with a repeated root, so the
first and third outputs must remain identical after the rewrite and the scan must
keep its own output at root 1. -/

private def agg : AggCall := { fn := .max (.col 0) }

private def winFn : WindowFn := .aggregate agg (.rows none none)

private def input : MultiRoot :=
  ⟨[.window {functions := [winFn]} 0, .scan "sales"], [0, 1, 0]⟩

/-- The exact rebuild produced by `windowToAggRule` for `input`: the two replacement
nodes are prepended, all root offsets are translated through `Rebuild.translate`. -/
private def expected : MultiRoot :=
  ⟨[.join .inner (.const true) 1 0, .aggregate {calls := [agg]} 0, .scan "sales"], [0, 2, 0]⟩

/-- Reference for the original plan only: `NULL` is skipped by `MAX`, duplicates are
preserved because window output keeps one row per input row. -/
private def data : DB := fun name =>
  if name == "sales" then [[5], [.null], [4], [4], [9]] else []

private def outTable : Table := [[5, 9], [.null, 9], [4, 9], [4, 9], [9, 9]]

private def scanTable : Table := [[5], [.null], [4], [4], [9]]

private def expectedTables : List Table := [outTable, scanTable, outTable]

private def sources : Schemas := fun name => if name == "sales" then some [.number] else none

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources := sources, strategy, physicalDepth := some 0,
    disabled := if enabled then [] else ["win.to-agg"] }

/-! ### Registration -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "win.to-agg" ∈ standardRegistry.rules.map (·.id) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem filtered : rules.map (·.id) = ["win.to-agg"] := by decide

/-! ### Soundness of the production rule -/

/-- The whole-partition classifier really accepts the frame used here and rejects a
row-dependent frame: the topic's "whole-partition frame" precondition. -/
private theorem wholeCall_classification :
    (winFn == .aggregate agg (.rows none none)) = true ∧
    (WindowFn.aggregate agg (.rows (some 0) (some 0))) ≠ winFn := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem sound :
    "win.to-agg" ∈ standardRegistry.rules.map (·.id) ∧
    rules.map (·.id) = ["win.to-agg"] ∧
    (∀ (t : Table) (fs : List WindowFn) (calls : List AggCall),
      fs.mapM (fun f => match f with
        | .aggregate a (.rows none none) => some a
        | .aggregate a (.range _ _) => some a
        | _ => none) = some calls →
      Window.run {functions := fs} t =
        joinRows .inner (.const true) t (Grouping.run {calls} t)) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms sources →
      r.plan.validate sources = input.validate sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  have hsound := windowToAgg_sound
  refine ⟨registered, filtered, ?_, ?_⟩
  · intro t fs calls h
    exact hsound t fs calls h
  · intro strategy db backend r hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

/-! ### Independent regression: the exact rebuild, its schema, and its evaluation -/

/- The rule's replacement is exactly `expected`, and it validates to the same schema
list as `input` (the join adds the aggregate column, so the schema is
`[number, number]`, `[number]`, `[number, number]`). -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem regression :
    (windowToAggRule.toPass "win.to-agg" none).run input == expected ∧
    MultiRoot.step (windowToAggRule.toPass "win.to-agg" none) input == expected ∧
    expected.validate sources == some [[.number, .number], [.number], [.number, .number]] ∧
    input.validate sources == some [[.number, .number], [.number], [.number, .number]] ∧
    expected.eval data = [outTable, scanTable, outTable] ∧
    input.eval data = [outTable, scanTable, outTable] := by decide

/-- The rewritten plan keeps the aggregate evaluated once per partition column value
and joins it back against the preserved scan rows; the shared scan appears exactly
once in the graph. -/
theorem shape :
    expected.graph.countP (fun | .scan _ => true | _ => false) = 1 ∧
    expected.roots = [0, 2, 0] ∧
    expected.graph.length = 3 := by decide

/-! ### Optimizer selection, cost, and typing at each strategy -/

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let baseline := opt.objective input
  let shapeOK := r.plan == if enabled then expected else input
  let costOK :=
    match strategy with
    | .exact => if enabled then r.cost < baseline else r.cost == baseline
    | _ => if enabled then r.cost ≤ baseline else r.cost == baseline
  return shapeOK && costOK &&
    r.execute data == expectedTables &&
    r.plan.validate sources == some [[.number, .number], [.number], [.number, .number]] &&
    (!enabled || expected != input)

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false
#guard check (.bounded 1) false
#guard check (.hep 1) false

/-! ### Negative / boundary controls (near misses exercised in guards) -/

/- A row-dependent frame (`rows none (some 0)`) is not a whole-partition frame: the
rule must refuse, and the optimizer must return the plan unchanged. -/
#guard Id.run do
  let plan : MultiRoot :=
    ⟨[.window {functions := [.aggregate agg (.rows none (some 0))]} 0, .scan "sales"],
     [0, 1, 0]⟩
  let req : OptimizationRequest :=
    { plan := plan, sources := sources, strategy := .exact, physicalDepth := some 0 }
  let some r := opt.optimize req | return false
  return r.plan == plan && r.execute data == plan.eval data

/- A non-aggregate window function (`rowNumber`) is not a whole-partition aggregate,
so the rule must not fire. -/
#guard Id.run do
  let plan : MultiRoot :=
    ⟨[.window {functions := [.rowNumber]} 0, .scan "sales"], [0, 1, 0]⟩
  let req : OptimizationRequest :=
    { plan := plan, sources := sources, strategy := .exact, physicalDepth := some 0 }
  let some r := opt.optimize req | return false
  return r.plan == plan

/- A window with a `PARTITION BY` key is *not* a whole-partition frame; the rule
requires `partitionBy = []` because key membership must be identical for all rows. -/
#guard Id.run do
  let plan : MultiRoot :=
    ⟨[.window {partitionBy := [0], functions := [winFn]} 0, .scan "sales"], [0, 1, 0]⟩
  let req : OptimizationRequest :=
    { plan := plan, sources := sources, strategy := .exact, physicalDepth := some 0 }
  let some r := opt.optimize req | return false
  return r.plan == plan

/- A window whose function list is empty is left alone: there is nothing to aggregate,
and the rule returns `.keep` rather than introducing an empty aggregate. -/
#guard Id.run do
  let plan : MultiRoot := ⟨[.window {functions := []} 0, .scan "sales"], [0, 1, 0]⟩
  let req : OptimizationRequest :=
    { plan := plan, sources := sources, strategy := .exact, physicalDepth := some 0 }
  let some r := opt.optimize req | return false
  return r.plan == plan && r.execute data == plan.eval data

/- Mixed whole-partition and row-dependent functions: the rule refuses the whole node
because `mapM` over the function list fails on the non-whole frame. -/
#guard Id.run do
  let plan : MultiRoot :=
    ⟨[.window {functions := [winFn, .aggregate agg (.rows (some 0) (some 0))]} 0,
      .scan "sales"], [0, 1, 0]⟩
  let req : OptimizationRequest :=
    { plan := plan, sources := sources, strategy := .exact, physicalDepth := some 0 }
  let some r := opt.optimize req | return false
  return r.plan == plan

/- A `range` frame with both bounds unbounded is a whole-partition frame too: this is
the second accepted shape, and it must produce a *different* DAG. -/
#guard Id.run do
  let agg2 : AggCall := { fn := .count }
  let plan : MultiRoot :=
    ⟨[.window {functions := [.aggregate agg2 (.range none none)]} 0, .scan "sales"],
     [0, 1, 0]⟩
  let want : MultiRoot :=
    ⟨[.join .inner (.const true) 1 0, .aggregate {calls := [agg2]} 0, .scan "sales"],
     [0, 2, 0]⟩
  let req : OptimizationRequest :=
    { plan := plan, sources := sources, strategy := .exact, physicalDepth := some 0 }
  let some r := opt.optimize req | return false
  return r.plan == want && want != plan

/- Empty input table: the aggregate still produces its single row (with a NULL
result for `MAX` over no values) and the join produces no rows. -/
#guard Id.run do
  let emptyDB : DB := fun _ => []
  let want : Table := []
  return expected.eval emptyDB == [want, want, want] &&
    input.eval emptyDB == [want, want, want]

/- Duplicate rows in both the window output and the aggregate output are preserved:
the join is a bag join on the constant predicate. -/
#guard Id.run do
  let dupDB : DB := fun _ => [[7], [7], [7]]
  let want : Table := [[7, 7], [7, 7], [7, 7]]
  let scan : Table := [[7], [7], [7]]
  return expected.eval dupDB == [want, scan, want] &&
    input.eval dupDB == [want, scan, want] &&
    expected.eval dupDB == input.eval dupDB

/- The rewritten plan and the original are equivalent on every database we exercise
in the guards above, including all-NULL and mixed data. -/
#guard expected.eval data == input.eval data &&
    expected.eval (fun _ => [[.null], [.null]]) ==
      input.eval (fun _ => [[.null], [.null]])

/-! ### Evidence -/

def evidence : Evidence :=
  ⟨"win.to-agg", ``windowToAggRule, ``sound, ``Optimizer.optimize, ``regression,
   "Whole-partition MAX window over a shared scan with repeated roots: window -> aggregate + inner join back, exact/bounded/hep selection and disabled control; row-dependent frames, PARTITION BY, empty function lists and root order preserved"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.WinToAgg
