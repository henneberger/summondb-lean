import SummonDB.Stream.Maintenance
import SummonDB.Tests.Coverage.Delta

namespace SummonDB.Tests.Coverage.StreamSkewAggSplit
open SummonDB.Stream SummonDB.Stream.Maintenance

/-! `stream.skew-agg-split` is registered as a maintenance topic, not a graph rewrite.
The production split of hot/cold groups is captured by `Maintenance.partialCount`,
`Maintenance.countPartitions` and `Maintenance.aggregate`.  Below we exercise the
actual production aggregation path and prove the equality contracts. -/

private def split : Maintenance :=
  {batchSize := 2, hotRows := 3, extraShards := 2, distinctEstimate := 4}

private def input : Table :=
  [[1], [2], [1], [3], [.null], [1]]

private def grouped : Node :=
  .aggregate {keys := [.col 0], calls :=
    [{fn := .count}, {fn := .countExpr (.col 0), distinct := true}]} 0

private def source := Node.scan "items"

/-- Non-vacuous witness: count-partitioning leaves the total count unchanged for
hot rows, cold rows, NULLs, duplicates, and the empty table. -/
theorem count_partition_sound (rows : Table) :
    ((countPartitions 3 rows).map SummonDB.count).sum = SummonDB.count rows := by
  exact countPartitions_eq (by decide : 0 < 3) rows

/-- The production `partialCount` matches the batch count. -/
theorem partial_count_sound (m : Maintenance) (rows : Table) :
    m.partialCount rows = SummonDB.count rows :=
  Maintenance.partialCount_eq m rows

/-- The production `Maintenance.aggregate` agrees with the declarative `Grouping.run`
on every table, including NULL groups and duplicate group keys. -/
theorem aggregate_sound (m : Maintenance) (spec : Grouping) (t : Table) :
    m.aggregate spec t = spec.run t :=
  Maintenance.aggregate_eq m spec t

/-- The hot/cold split's key-union path is idempotent with respect to unique rows. -/
theorem group_keys_sound (m : Maintenance) (rows : Table) :
    m.groupKeys rows = rows.eraseDups :=
  Maintenance.groupKeys_eq m rows

/-- The skew split's distinct-count path matches `distinctBy` on values. -/
theorem distinct_count_sound (m : Maintenance) (rows : Table) :
    m.distinctCount rows = (distinctBy (fun a b => a == b) rows).length :=
  Maintenance.distinctCount_eq m rows

private def check (m : Maintenance) (strategy : Strategy) (rows : Table) : Bool := Id.run do
  let plan : MultiRoot := ⟨[grouped, source], [0, 0]⟩
  let opt : Optimizer := ⟨{rows := fun _ => 100}⟩
  let some r := opt.optimize
    {plan, sources := fun _ => some [.number], strategy} | return false
  let some root := r.plan.roots.head? | return false
  let n :: tail := r.plan.graph.drop root | return false
  let fast := m.offer (fun s => if s == "items" then rows else []) (read (fun s =>
      if s == "items" then rows else [])) n
  let expected := [[1, 3, 1], [2, 1, 1], [3, 1, 1], [.null, 1, 0]]
  return fast.isSome && r.execute (fun s => if s == "items" then rows else [])
      {stream := some m} == [expected, expected] &&
    r.execute (fun s => if s == "items" then rows else []) == [expected, expected] &&
    (if rows.isEmpty then expected = intendedEmpty else true)

private def intendedEmpty : Table := []

#guard check split .exact input
#guard check split (.bounded 1) input
#guard check split (.hep 1) input
#guard check ({split with distinctEstimate := 0, hotRows := 100} : Maintenance) .exact input
#guard check split .exact [[1], [1], [1], [1]]
#guard check split .exact [[.null], [.null]]
#guard check split .exact []

#guard ((countPartitions 3 [[1], [1], [1], [1]]).map List.length) == [2, 1, 1]
#guard split.distinctBuckets input == 3
#guard ({split with distinctEstimate := 0} : Maintenance).distinctBuckets input == 1
#guard split.salt [[1], [2]] == 1
#guard split.salt [[1], [1], [1]] == 3

end SummonDB.Tests.Coverage.StreamSkewAggSplit
