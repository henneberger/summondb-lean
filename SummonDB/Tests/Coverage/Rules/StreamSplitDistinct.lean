import SummonDB.Stream.Maintenance
import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.StreamSplitDistinct
open DAG SummonDB.Stream Verification

/-!
# `stream.split-distinct` — partial-final split for skewed `COUNT DISTINCT`

-- GAP: `stream.split-distinct` is **not** a registered optimizer rule ID in this production
-- tree: it appears only as a topic-inventory string, and no `Rule` (hence no
-- `standardRegistry` entry, no `RuleDescriptor.accepts`, and no `Optimizer.optimize`
-- witness) constructs it. No `Verification.Evidence` entry is emitted here.

The closest real production primitive is the partial/final `COUNT(DISTINCT e)` machinery in
`SummonDB.Stream.Maintenance`:

* the partial level: `Maintenance.distinctBuckets` chooses `B` buckets (`1` when the distinct
  estimate is cold, `m.salt rows = extraShards + 1` once it is hot), and
  `saltBuckets n rowBucket rows` partitions the seen values across those buckets via
  `rowBucket r = (hash r).toNat`. The distinct-value state is therefore spread over `B`
  tasks instead of piling up on one.
* the final level: `Maintenance.distinctCount` sums the per-bucket distinct counts.
* `Maintenance.call` routes `⟨.countExpr e, true, p, []⟩` through
  `distinctCount (values e (t.filter (test p)))`, and `Maintenance.aggregate` serves the
  *grouped* `COUNT(DISTINCT e)` — `COUNT(DISTINCT user_id) GROUP BY day` — through it.

`Maintenance.distinctCount_eq` + `saltedCountDistinct_sound` are the exactness argument:
every distinct value lands in exactly one bucket, so the sum of per-bucket distinct counts is
the overall distinct count. `Maintenance.aggregate_eq` then lifts this to whole grouped
plans, and `Maintenance.countValues` strips the private `values` wrapper so NULLs and
non-numeric duplicates are handled by the real `distinctBy` pairwise `eval` comparison.
-/

/-! ## Production declarations used below -/

private def sample : Maintenance :=
  {batchSize := 2, hotRows := 3, extraShards := 2, distinctEstimate := 4}

private def cold : Maintenance := {sample with distinctEstimate := 0}

private def hot : Maintenance := {sample with distinctEstimate := 4, hotRows := 3}

private def rows1 : Table := [[1], [2], [1], [3], [.null], [1]]

private def src := Node.scan "items"

private def sources : Schemas := fun _ => some [.number]

private def db : DB := fun _ => rows1

private def request (p : MultiRoot) : OptimizationRequest :=
  {plan := p, sources}

/-! ## Independent explicit expected tables and schemas -/

private def groupedTable : Table :=
  [[1, 3, 1], [2, 1, 1], [3, 1, 1], [.null, 1, 0]]

private def globalDistinct : Table := [[3]]

private def groupedSchema : Schema := [.number, .number, .number]

private def globalSchema : Schema := [.number]

/-- `COUNT(DISTINCT user_id) GROUP BY day`: key column 0, distinct expression column 0. -/
private def groupedNode : Node := .aggregate
  {keys := [.col 0],
   calls := [{fn := .count}, {fn := .countExpr (.col 0), distinct := true}]} 0

private def groupedPlan : MultiRoot := ⟨[groupedNode, src], [0, 1, 0]⟩

private def opt : Optimizer :=
  {stats := {rows := fun _ => 100, selectivity := fun _ => 1000}}

private def run (strategy : Strategy) : Bool := Id.run do
  let q := request groupedPlan
  let some r := opt.optimize {q with strategy}
    | return false
  return r.plan.validate q.sources == groupedPlan.validate q.sources &&
    r.execute db == [groupedTable, db "items", groupedTable] &&
    r.plan == groupedPlan

/-! ## Executable contract: the partial/final split is exact -/

-- Bucket count selection: a cold estimate keeps one bucket; a hot one splits into
-- `extraShards + 1 = 3` (the partial level).
#guard cold.distinctBuckets rows1 == 1
#guard hot.distinctBuckets rows1 == 3
#guard hot.distinctBuckets rows1 == hot.salt rows1

-- The salted partial level really partitions: `saltBuckets 3` keeps every row and
-- preserves the total per-bucket distinct count of the unsalted set.
#guard (saltBuckets 0 rowBucket rows1) == []
#guard (saltBuckets 3 rowBucket rows1).flatten.length == rows1.length
#guard ((saltBuckets 3 rowBucket rows1).map fun b => b.eraseDups.length).sum ==
    rows1.eraseDups.length

-- Boundary: an empty input yields a zero distinct count under both bucket choices.
#guard hot.distinctCount [] == 0
#guard cold.distinctCount [] == 0

-- Exactness of the split total on a table with NULLs and duplicates:
-- rows `[1],[2],[1],[3],[.null],[1]` have 4 distinct rows.
#guard hot.distinctCount rows1 == 4
#guard cold.distinctCount rows1 == 4
#guard hot.distinctCount rows1 == rows1.eraseDups.length

-- A single-row table (one bucket each way).
#guard hot.distinctCount [[7]] == 1
#guard cold.distinctCount [[7]] == 1

-- NULL-only input: the null row is one distinct value.
#guard hot.distinctCount [[.null], [.null]] == 1

-- Near miss: duplicates collapse, so a hot table of one repeated value has distinct count 1
-- even though it is split over 3 buckets.
#guard hot.distinctCount [[5], [5], [5], [5]] == 1
#guard hot.distinctCount [[5], [5], [5], [5]] != 4

/-! ## The served aggregate and the grouped plan -/

-- `Maintenance.call` serves `COUNT(DISTINCT e)` through the split distinct count.
#guard (hot.call rows1 (.mk (.countExpr (.col 0)) true (.const true) [])).val == .num 3
#guard (cold.call rows1 (.mk (.countExpr (.col 0)) true (.const true) [])).val == .num 3
-- Its predicate-filtered variant agrees with the filtered distinct count.
#guard (hot.call rows1 (.mk (.countExpr (.col 0)) true (.gt (.col 0) (.lit 1)) [])).val ==
    .num 2
-- Plain `COUNT(*)` is *not* routed through the distinct split.
#guard (hot.call rows1 (.mk .count false (.const true) [])).val == .num 6

-- The grouped plan is served exactly: independent explicit table, column-by-column.
#guard (hot.aggregate
    {keys := [.col 0],
     calls := [{fn := .count}, {fn := .countExpr (.col 0), distinct := true}]} rows1) ==
    groupedTable
#guard (cold.aggregate
    {keys := [.col 0],
     calls := [{fn := .count}, {fn := .countExpr (.col 0), distinct := true}]} rows1) ==
    groupedTable
#guard groupedTable.length == 4
#guard groupedTable.all (·.length == groupedSchema.length)

-- Empty input: no groups, hence no aggregate rows (independent of the bucket choice).
#guard (hot.aggregate
    {keys := [.col 0], calls := [{fn := .countExpr (.col 0), distinct := true}]} []) == []
#guard (cold.aggregate
    {keys := [.col 0], calls := [{fn := .countExpr (.col 0), distinct := true}]} []) == []

-- Global (ungrouped) `COUNT(DISTINCT e)` uses the same split path.
#guard (hot.aggregate {calls := [{fn := .countExpr (.col 0), distinct := true}]} rows1) ==
    globalDistinct
#guard globalDistinct.all (·.length == globalSchema.length)

-- The optimizer keeps this plan (no registered rule fires on a grouped count-distinct).
#guard run .exact
#guard run (.bounded 1)
#guard run (.hep 1)

-- Positive/negative boundary: the grouped plan type-checks against its single-column
-- source schema and is refused against a wrong-width schema.
#guard groupedPlan.validate sources == some [groupedSchema, [.number], groupedSchema]
#guard (groupedPlan.validate (fun _ => some [])).isSome ==
    false

/-! ## Theorems -/

/-- The partial/final split total is exact for every `Maintenance`, on every table: this is
    `Maintenance.distinctCount_eq` — the per-bucket distinct counts chosen by
    `distinctBuckets` sum to the one-shot distinct count. -/
theorem distinctCount_split (m : Maintenance) (rows : Table) :
    m.distinctCount rows = (distinctBy (fun a b => a == b) rows).length :=
  m.distinctCount_eq rows

/-- The bucket count selected at the partial level is always positive (`B ≥ 1`), and it is
    `1` for a cold distinct estimate and `m.salt rows` once the estimate is hot. -/
theorem distinctBuckets_boundary (m : Maintenance) (rows : Table) :
    m.distinctBuckets rows =
      (if m.distinctEstimate ≥ m.hotRows then m.salt rows else 1) ∧
    0 < m.distinctBuckets rows := by
  unfold Maintenance.distinctBuckets
  constructor
  · rfl
  · split_ifs
    · unfold Maintenance.salt
      split_ifs <;> omega
    · omega

/-- The served grouped `COUNT(DISTINCT e)` plan is exactly `Grouping.run` for every
    `Maintenance` and every input table, so the split-distinct path never changes the
    observable grouped rows. -/
theorem aggregate_split_distinct (m : Maintenance) (spec : Grouping) (t : Table) :
    m.aggregate spec t = spec.run t :=
  m.aggregate_eq spec t

/-- `Maintenance.call` agrees with `AggCall.run` on the distinct-count-argument form
    (`COUNT(DISTINCT e)`), the shape the split-distinct path serves. -/
theorem call_distinct_exact (m : Maintenance) (e : Expr) (p : Pred) (t : Table) :
    (m.call t ⟨.countExpr e, true, p, []⟩).val =
      (AggCall.mk (.countExpr e) true p []).run t :=
  (m.call t ⟨.countExpr e, true, p, []⟩).property

/-- Independent regression: production bucket selection, the split total, the salted
    partition, and the grouped aggregate, each against an explicit expected value on a
    skewed duplicate- and NULL-heavy table. -/
theorem regression :
    hot.distinctBuckets [[5], [5], [5], [5]] == 3 ∧
    hot.distinctCount [[5], [5], [5], [5]] == 1 ∧
    hot.distinctCount [[1], [2], [1], [3], [.null], [1]] == 4 ∧
    (saltBuckets 3 rowBucket [[1], [2], [1], [3], [.null], [1]]).flatten.length == 6 ∧
    (hot.aggregate
      {keys := [.col 0],
       calls := [{fn := .count}, {fn := .countExpr (.col 0), distinct := true}]}
      [[1], [2], [1], [3], [.null], [1]]).length == 4 := by
  have hlen : (saltBuckets 3 rowBucket [[1], [2], [1], [3], [.null], [1]]).flatten.length = 6 :=
    (saltBuckets_flatten_perm (by decide) rowBucket _).length_eq
  simp only [distinctCount_split, Maintenance.aggregate_eq, hlen]
  decide

end SummonDB.Tests.Coverage.StreamSplitDistinct
