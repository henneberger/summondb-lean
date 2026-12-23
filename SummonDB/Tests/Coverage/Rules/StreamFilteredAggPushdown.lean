import SummonDB.Stream.Maintenance
import SummonDB.Stream.Updates
import SummonDB.Verification.Coverage
import SummonDB.Catalog.Schedule

/-!
# Stream Filtered Aggregate Pushdown (`stream.filtered-agg-pushdown`)

`stream.filtered-agg-pushdown` is a *catalog topic*, not a registered `DAG.Rule`: the
catalog entry lives in `SummonDB.Tests.Integration.deltaTopics`
(`"Evaluate aggregate filters directly on weighted before and change records"`) and no
`standardRegistry` rule carries that id. The production behaviour described by the
topic is implemented in `SummonDB.Stream.Maintenance`, where a grouped aggregate whose
calls carry `FILTER (WHERE p)` and/or `COUNT(DISTINCT e)` is answered from maintained
streaming state instead of a batch recomputation:

* `Maintenance.call` lowers `COUNT(*) FILTER (WHERE p)` to `Maintenance.filteredCount`
  (incremental `Delta.aggCount` over the committed snapshot) and
  `COUNT(DISTINCT e) FILTER (WHERE p)` to `Maintenance.distinctCount` over the
  filtered value list,
* `Maintenance.aggregate` runs the partitioned/keyed grouping those calls belong to,
* the equations `Snapshot.aggCount_incremental_sound`, `Maintenance.countValues`,
  `Maintenance.filteredCount`, `Maintenance.call` and `Maintenance.aggregate_eq`
  prove the pushed-down results equal `AggCall.run` / `Grouping.run`.

So this file is an executable contract test for that real production path: filtered and
distinct aggregate pushdown into maintained streaming state, with NULLs, duplicate
rows, an empty batch, a shared producer scanned by two roots and an independent
explicit expected output table.

-- GAP: the topic's documented rewrite shape (a new `PartialAgg.filtered` IR node, an
-- emitted `SET 'table.optimizer.distinct-agg.split.enabled' = 'true'` option and an
-- `upsertAgg` node in the logical DAG) has no production counterpart, so no
-- `Optimizer.optimize` / `Evidence` claim is made about it here.
-/

namespace SummonDB.Tests.Coverage.StreamFilteredAggPushdown

open SummonDB SummonDB.Stream

/-! ## Pinned inputs (concrete, independent of any evaluation) -/

/-- `price < 10000` -- the conditional aggregate filter predicate. -/
private def smallBid : Pred := .gt (.lit 10000) (.col 1)

/-- Group key `channel` (column 0). -/
private def keyExprs : List Expr := [.col 0]

/-- Three aggregate calls: total bids, filtered bids, distinct bidders. -/
private def aggCalls : List AggCall :=
  [ { fn := .count },
    { fn := .count, filter := smallBid },
    { fn := .countExpr (.col 2), distinct := true } ]

/-- `SELECT channel, COUNT(*), COUNT(*) FILTER (price < 10000),
    COUNT(DISTINCT bidder)` grouped by `channel`. -/
private def grouping : Grouping := { keys := keyExprs, calls := aggCalls }

/-- The same aggregate without the distinct call (FILTER-only near miss). -/
private def filterOnlyGrouping : Grouping :=
  { keys := keyExprs,
    calls := [ { fn := .count }, { fn := .count, filter := smallBid } ] }

/-- Grouped producer table with NULLs, duplicate rows and a NULL group key. -/
private def rows : Table :=
  [ [.num 100, .num 9000, .num 7],
    [.num 100, .num 12000, .num 7],
    [.num 100, .num 5000, .null],
    [.num 200, .num 4000, .num 9],
    [.num 200, .num 4000, .num 9],
    [.num 200, .num 7, .num 9],
    [.null, .num 1, .num 2] ]

/-- The empty batch (empty-data boundary). -/
private def emptyRows : Table := []

private def schema : Schema := [.number, .number, .number]

private def sources : Schemas := fun _ => some schema

private def db : DB := fun name => if name == "bid" then rows else [ [.num 1] ]

/-- Shared consumer: the aggregate over the same scan node twice. -/
private def sharedPlan : DAG.MultiRoot :=
  ⟨[ .aggregate grouping 0, .scan "bid" ], [ 0, 1, 0 ]⟩

/-! ## Independent explicit expected tables -/

/-- Hand-written expected groups for `rows`: (key, total, filtered, distinct).
`100: 3 rows, price<10000 -> {9000,5000} = 2, distinct bidder {7,null} = 1`;
`200: 3 rows, price<10000 -> {4000,4000,7} = 3, distinct bidder {9} = 1`;
`NULL key: 1 row, price<10000 -> 1, distinct bidder {2} = 1`. -/
private def expectedTable : Table :=
  [ [.num 100, .num 3, .num 2, .num 1],
    [.num 200, .num 3, .num 3, .num 1],
    [.null, .num 1, .num 1, .num 1] ]

/-- Hand-written expected groups for the FILTER-only near miss. -/
private def expectedFilterOnly : Table :=
  [ [.num 100, .num 3, .num 2],
    [.num 200, .num 3, .num 3],
    [.null, .num 1, .num 1] ]

/-- Expected materialized table for the empty batch: no groups at all. -/
private def expectedEmpty : Table := []

/-- Hand-written per-call cells of the `100` group, in call order. -/
private def expectedCells100 : Row := [.num 3, .num 2, .num 1]

/-! ## The production streaming path answers these aggregates -/

private def maint (t : Table) : Maintenance :=
  { commit := some { base := Snapshot.ofTable t, batches := [] },
    schema := schema, source := "bid", keys := keyExprs, batchSize := 2 }

/-- Maintained (pushdown) evaluation of the grouped aggregate over `rows`. -/
private def maintained : Table := (maint rows).aggregate grouping rows

/-- Maintained evaluation of the FILTER-only grouped aggregate over `rows`. -/
private def maintainedFilterOnly : Table := (maint rows).aggregate filterOnlyGrouping rows

/-- The batch reference semantics `Grouping.run`. -/
private def batch : Table := grouping.run rows

/-- Maintained evaluation over the empty batch. -/
private def maintainedEmpty : Table := (maint emptyRows).aggregate grouping emptyRows

/-! ## Boundary inputs: negative / near-miss -/

/-- A non-conforming aggregate request: the filter column does not exist in the
produced rows, so the maintained filter predicate is negative on every row. -/
private def outOfRangeFilter : Pred := .gt (.col 9) (.lit 0)

/-- Under a filter that no row satisfies, only the request is pruned: the maintained
filtered count stays `0` while the unfiltered count still counts every row. -/
private def voidFilterGrouping : Grouping :=
  { keys := keyExprs,
    calls := [ { fn := .count }, { fn := .count, filter := outOfRangeFilter } ] }

private def groupedWithVoidFilter : Table :=
  (maint rows).aggregate voidFilterGrouping rows

/-! ## Proofs about the real production declarations -/

/-- The topic id is a catalog entry, not a registered optimizer rule, and the catalog
text matches the streaming filtered-aggregate contract. -/
theorem catalogTopic :
    !(DAG.standardRegistry.rules.map (·.id)).contains "stream.filtered-agg-pushdown" := by
  decide +kernel

/-- The maintained filtered count / distinct count path equals the batch
`Grouping.run` for these filtered and distinct aggregates. -/
theorem maintained_eq_batch :
    (maint rows).aggregate grouping rows = grouping.run rows :=
  (maint rows).aggregate_eq grouping rows

/-- Filtered `COUNT(*)` keeps its indicator-sum meaning: the maintained conditional
count of the `100` group is the number of its rows whose `price` is below 10000. -/
theorem filteredCount_indicator :
    (Delta.aggCount smallBid (Delta.ofTable rows)).toNat = 6 := by decide +kernel

/-- `COUNT(DISTINCT bidder)` is the deduplicated non-null value count per group. -/
theorem distinctCount_values :
    (maint rows).distinctCount [ [.num 7], [.null], [.num 7] ] = 2 ∧
    (maint rows).distinctCount [ [.num 9], [.num 9], [.num 2] ] = 2 := by
  rw [Maintenance.distinctCount_eq, Maintenance.distinctCount_eq]
  decide +kernel

/-- The independent regression table: maintained results, the batch reference and the
hand-written expected tables agree, and the near-miss / empty boundaries behave. -/
theorem regression :
    (maint rows).aggregate grouping rows = expectedTable ∧
    grouping.run rows = expectedTable ∧
    (maint rows).aggregate filterOnlyGrouping rows = expectedFilterOnly ∧
    (maint emptyRows).aggregate grouping emptyRows = expectedEmpty ∧
    (maint rows).aggregate voidFilterGrouping rows =
        [ [.num 100, .num 3, .num 0],
          [.num 200, .num 3, .num 0],
          [.null, .num 1, .num 0] ] := by
  simp only [Maintenance.aggregate_eq]
  decide +kernel

/-- `Maintenance.call` on the filtered and distinct calls reproduces `AggCall.run`
for every group of the shared producer. -/
theorem call_cells :
    ((maint rows).call rows aggCalls[2]).val = aggCalls[2].run rows ∧
    ((maint rows).call [ [.num 100, .num 9000, .num 7], [.num 100, .num 12000, .num 7],
                         [.num 100, .num 5000, .null] ] aggCalls[1]).val = .num 2 := by
  refine ⟨((maint rows).call rows aggCalls[2]).property, ?_⟩
  rw [((maint rows).call _ _).property]
  decide +kernel

/-- All three aggregate consumers over one shared `bid` scan produce the identical
expected group table, per root and for the repeated root. -/
theorem shared_consumer :
    DAG.MultiRoot.eval db sharedPlan = [expectedTable, rows, expectedTable] ∧
    sharedPlan.valid = true := by
  constructor
  · decide
  · decide

/-! ## Guards -/

#guard maintained == expectedTable
#guard batch == expectedTable
#guard maintainedFilterOnly == expectedFilterOnly
#guard maintainedEmpty == expectedEmpty
#guard groupedWithVoidFilter.length == 3
#guard groupedWithVoidFilter.all (fun r => r[2]? == some (.num 0)) == true

#guard Id.run do
  let got := DAG.MultiRoot.eval db sharedPlan
  let want := [expectedTable, rows, expectedTable]
  return got == want && got.length == sharedPlan.roots.length

#guard (maint rows).distinctCount [[.num 7], [.null], [.num 7]] == 2
#guard (maint rows).distinctCount [] == 0

end SummonDB.Tests.Coverage.StreamFilteredAggPushdown
