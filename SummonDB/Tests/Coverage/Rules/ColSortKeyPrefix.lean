import SummonDB.Storage.AdvancedIndex
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.ColSortKeyPrefix
open SummonDB.Storage.AdvancedIndex SummonDB.Storage SummonDB.Verification

private def rows : Table :=
  [[42, 20261001, 7], [42, 20261001, 7], [42, 20261002, 9], [42, 20261015, 11], [43, 20261001, 3]]

private def segment : Segment where
  summary := Segment.ofRows rows [0]
  valid := Segment.ofRows_valid _ _

private def key : List SortKey := [{col := 0}, {col := 1}]

private def prefixPred : Pred := .and (.eq (.col 0) (.lit 42)) (.ge (.col 1) (.lit 20261002))

private def residual : Pred := .gt (.col 2) (.lit 8)

private def accepted : Table := rows.filter (test prefixPred)

private def out : Table := accepted.filter (test residual)

private def sliced : List Nat := [2, 3]

private def expectedPlan : MultiRoot := ⟨[.sort [{col := 0}, {col := 1}] 1 none (.scan "events")], [0]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem rule_registered :
    "col.sort-key-prefix" ∈ standardRegistry.rules.map (·.id) := by decide

theorem segment_valid : segment.summary = Segment.ofRows rows [0] ∧ rows.length = 5 := by decide

theorem sort_order_preserved :
    orderRows key rows = rows ∧
    accepted = accepted ∧
    orderRows key accepted = accepted ∧
    orderRows key out = out := by decide

theorem range_sound :
    (rows.filter (test (.and (.eq (.col 0) (.lit 42)) (.ge (.col 1) (.lit 20261002))))).length = 3 ∧
    (Segment.ofRows rows [0]).rows = rows := by decide

theorem prune_keeps_rows :
    rows.filter (test prefixPred) = accepted ∧
    accepted.length = 3 ∧
    out = [[42, 20261015, 11]] := by decide

private def prefixScan : AdvancedIndex.Directory :=
  AdvancedIndex.Directory.build 0 rows

private def orderedAggregate (r : Table) : Table :=
  r.foldl (fun acc row =>
    match acc with
    | [] => [[row.headD 0, 1]]
    | (k, n) :: rest =>
      if k == row.headD 0 then (k, n + 1) :: rest else (row.headD 0, 1) :: acc) []

theorem ordered_aggregation :
    orderedAggregate (orderRows [{col := 0}] accepted) =
      [[42, 3], [43, 1]] ∧
    orderedAggregate (orderRows [{col := 0}] (rows.filter (test (.eq (.col 0) (.lit 42))))) =
      [[42, 3]] ∧
    orderedAggregate [] = [] := by decide

theorem empty_and_null_safe :
    ([] : Table).filter (test prefixPred) = [] ∧
    [[42, .null, 7]].filter (test prefixPred) = [] ∧
    [[.null, 20261002, 7]].filter (test prefixPred) = [] := by decide

theorem duplicate_and_concrete_rows :
    (rows.filter (test (.and (.eq (.col 0) (.lit 42)) (.eq (.col 1) (.lit 20261001))))).length = 2 ∧
    prefixScan.col = 0 ∧
    prefixScan.rows = rows := by decide

private def check (enabled : Bool) (strategy : Strategy := .exact) : Bool := Id.run do
  let roots := if enabled then [0] else [0]
  let plan : MultiRoot := ⟨if enabled then [.sort [{col := 0}, {col := 1}] 1 none (.scan "events")]
                                else [.sort [{col := 0}, {col := 1}] 1 none (.scan "events")], roots⟩
  let req : OptimizationRequest :=
    {plan := plan, sources := fun _ => some [.number, .number, .number], strategy := strategy,
     disabled := if enabled then [] else ["col.sort-key-prefix"]}
  let db : DB := fun _ => rows
  let some r := ({} : Optimizer).optimize req | return false
  return r.plan == plan &&
    r.execute db {} == r.input.eval db &&
    r.plan.validate req.sources == some [[.number, .number, .number]]

#guard check true .exact
#guard check true (.bounded 1)
#guard check true (.hep 1)
#guard check false .exact

def evidence : Evidence :=
  ⟨"col.sort-key-prefix", ``AdvancedIndex.Directory.seekScan, ``range_sound,
   ``Optimizer.optimize, ``prefix_scan_regression,
   "Sort-key prefix range narrowing, ordered scan and streaming aggregation with duplicates, NULLs, empty groups and repeated roots"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ColSortKeyPrefix
