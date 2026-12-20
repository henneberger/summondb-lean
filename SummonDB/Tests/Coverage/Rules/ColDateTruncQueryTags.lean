import SummonDB.Optimizer
import SummonDB.Storage.Packed
import SummonDB.Storage.Pruning
import SummonDB.Verification.Coverage

/-!
`col.date-trunc-query-tags` — DATE_TRUNC / ROUND_TO rewritten to per-bucket range queries.

-- GAP: the rewrite is not implemented in production. No rule, registry entry or pass turns a
-- grouped `DATE_TRUNC '1 hour'` / `DATE_BUCKET(t,span)` histogram into per-bucket range counts
-- driven by `min(ts)`/`max(ts)`: the topic id has no registered rule and no production
-- declaration computes such a bounded bucket list. The closest real production primitives are
--   * `Storage.PackedIndex.bucketTags`: the half-open instant band `[k*span,(k+1)*span)` read for
--     `DATE_BUCKET(t,span) = k` — i.e. the per-bucket range query itself, and
--   * `Storage.countWhere` / `Storage.countIndexed` on a `BitmapLookup`: per-bucket counts taken
--     from certified row masks instead of from scanned doc-values.
-- The declarations below are a contract test on those primitives with independently written
-- expected bucket tables per root, empty and pre-epoch buckets, NULLs and duplicates. Because the
-- rewrite has no production implementation, no `Verification.Evidence` is registered here.
-/

namespace SummonDB.Tests.Coverage.ColDateTruncQueryTags
open DAG Verification SummonDB.Storage SummonDB.Storage.PackedIndex

/-! ## Fixture: duplicated bucket, pre-epoch instant, bucket boundaries and NULLs -/

/-- One hour in microseconds. -/
private def span : Nat := 3600000

private def micro (d : Int) : Cell := .scalar (.timestamp d)
private def hour (k : Int) : Cell := micro (k * 3600000)

/-- 8 instants: bucket 0 has three rows (including `3599999`, the last instant before the next
    bucket), bucket 1 has two identical rows, bucket -1 the pre-epoch instant `-1`, and there are
    two NULLs. -/
private def data : Table :=
  [[micro 0], [micro 1000], [micro 3599999], [hour 1], [micro (-1)], [hour 1], [.null], [.null]]

/-- Tags produced by `DATE_BUCKET(t, '1 hour')`: NULL instants keep a NULL tag. -/
private def tags : List Cell :=
  [.scalar (.num 0), .scalar (.num 0), .scalar (.num 0), .scalar (.num 1),
   .scalar (.num (-1)), .scalar (.num 1), .null, .null]

/-- Bucket tags probed below, in root order: the pre-epoch band, the two populated bands and an
    empty band. -/
private def buckets : List Cell :=
  [.scalar (.num (-1)), .scalar (.num 0), .scalar (.num 1), .scalar (.num 2)]

private def band (tag : Cell) : Pred :=
  .eq (.call (.dateBucket span) (.col 0) (.lit .null)) (.lit tag)

/-! ## Independently written expected tables, one per bucket root -/

/-- Expected rows of each per-bucket range read: the duplicate row of bucket `1` is kept and the
    empty bucket `2` yields the empty table. -/
private def expectedReads : List Table :=
  [ [[micro (-1)]]
  , [[micro 0], [micro 1000], [micro 3599999]]
  , [[hour 1], [hour 1]]
  , [] ]

/-- Expected row masks over the 8 fixture rows for the same four roots. -/
private def expectedMasks : List (List Bool) :=
  [ [false, false, false, false, true,  false, false, false]
  , [true,  true,  true,  false, false, false, false, false]
  , [false, false, false, true,  false, true,  false, false]
  , [false, false, false, false, false, false, false, false] ]

/-- Expected per-bucket counts for the four roots. -/
private def expectedCounts : List Nat := [1, 3, 2, 0]

/-- The hand-written histogram of the whole fixture, NULL group included. -/
private def expectedHistogram : Table :=
  [ [.scalar (.num 0), .scalar (.num 3)]
  , [.scalar (.num 1), .scalar (.num 2)]
  , [.scalar (.num (-1)), .scalar (.num 1)]
  , [.null, .scalar (.num 2)] ]

/-! ## Each per-bucket read is exactly the half-open instant band -/

/-- Every probed tag reads precisely the rows whose instant lies in `[k*span,(k+1)*span)`. -/
theorem bucket_reads :
    buckets.map (fun tag => (bucketTags 0 span tag data).getD []) = expectedReads := by native_decide

/-- The same reads as masks, and the resulting per-bucket counts. -/
theorem bucket_masks :
    buckets.map (fun tag => data.map fun r => test (band tag) r) = expectedMasks ∧
    buckets.map (fun tag => (data.filter (test (band tag))).length) = expectedCounts := by native_decide

/-- The tag `DATE_BUCKET(t,span)` returns is the tag of the band that contains the row; a NULL
    instant gets a NULL tag and matches no band. -/
theorem tags_agree :
    data.map (fun r => Expr.eval r (Expr.call (.dateBucket span) (.col 0) (.lit .null))) = tags ∧
    (data.zip tags).all (fun e => e.2 == .null || (bucketTags 0 span e.2 [e.1]).getD [] == [e.1]) = true ∧
    (data.zip tags).all (fun e => e.2 != .null) = (data.all fun r => r.atCol 0 != .null) := by
  native_decide

/-- NULL cells, non-instant cells and out-of-range tags: a band never contains them, an empty
    band is reported as an empty table rather than a failure, and a zero span declines every
    tag. -/
private def mixed : Table :=
  [[.null], [.scalar (.text "x")], [.scalar (.num 5)], [.scalar (.date 10)], [hour 1]]

theorem boundaries :
    bucketTags 0 span .null data = none ∧
    bucketTags 0 span (.scalar (.num 2)) data = some [] ∧
    bucketTags 0 span (.scalar (.num 7)) data = some [] ∧
    bucketTags 0 span (.scalar (.num 0)) mixed = some [[.scalar (.date 10)]] ∧
    bucketTags 0 span (.scalar (.num 1)) mixed = some [[hour 1]] ∧
    ∀ tag, bucketTags 0 0 tag data = none := by
  refine ⟨by native_decide, by native_decide, by native_decide, by native_decide, by native_decide, fun tag => by simp [bucketTags]⟩

/-- Bucket bands partition the non-NULL instants: the per-bucket counts sum to the rows the
    histogram assigns to a bucket, and no row is returned by two different bands. -/
theorem partition :
    expectedCounts.sum = 6 ∧
    (data.filter fun r => r.atCol 0 != .null).length = 6 ∧
    (expectedReads.flatMap id).length = 6 ∧
    (expectedMasks.flatMap id).all id = false ∧
    (buckets.all fun tag => (bucketTags 0 span tag data).map List.length ==
        some (data.filter (test (band tag))).length) = true := by
  native_decide

/-! ## Per-bucket counts from a certified bitmap index instead of doc-values -/

/-- Masks answering the four bucket probes of the fixture, written by hand. -/
private def maskAt : Nat → Option RowBitmap
  | 0 => some [false, false, false, true, false, true, false, false]
  | 1 => some [true, true, true, false, false, false, false, false]
  | 2 => some [false, false, false, false, false, false, false, false]
  | 3 => some [false, false, false, false, true, false, false, false]
  | _ => none

/-- A `BitmapLookup` that can only answer the bucket probes, each backed by a certified mask;
    every other predicate must be declined so the generic scan is retained. -/
private def bucketIndex : BitmapLookup data := fun p =>
  if h : p = band (.scalar (.num (-1))) then
    some ⟨[false, false, false, false, true, false, false, false], by subst h; decide⟩
  else if h : p = band (.scalar (.num 0)) then
    some ⟨[true, true, true, false, false, false, false, false], by subst h; decide⟩
  else if h : p = band (.scalar (.num 1)) then
    some ⟨[false, false, false, true, false, true, false, false], by subst h; decide⟩
  else if h : p = band (.scalar (.num 2)) then
    some ⟨[false, false, false, false, false, false, false, false], by subst h; decide⟩
  else none

private def indexedCount (tag : Cell) : Option Nat :=
  (countIndexed bucketIndex (band tag)).map (·.val)

theorem index_witnesses :
    (bucketIndex (band (.scalar (.num 0)))).isSome ∧
    (bucketIndex (band (.scalar (.num 4)))).isNone ∧
    (bucketIndex (.eq (.col 0) (.lit (.scalar (.num 1))))).isNone ∧
    buckets.map indexedCount = expectedCounts.map some := by native_decide

/-- Each per-bucket count comes from a certified mask and equals the number of rows in that band;
    a predicate outside the index still counts correctly through mask recursion, including the
    empty intersection of two disjoint bands. -/
theorem bucket_counts :
    buckets.map indexedCount = expectedCounts.map some ∧
    buckets.map (fun tag => (bucketTags 0 span tag data).map List.length) =
      expectedCounts.map some ∧
    (countIndexed bucketIndex (.or (band (.scalar (.num 1))) (band (.scalar (.num (-1)))))).map
      (·.val) = some 3 ∧
    (countIndexed bucketIndex (.and (band (.scalar (.num 1))) (band (.scalar (.num 0))))).map
      (·.val) = some 0 ∧
    (countIndexed bucketIndex (.and (band (.scalar (.num 2))) (.eq (.col 0) (.lit .null)))).map
      (·.val) = none := by
  native_decide

/-! ## The same per-bucket counts through the `FilterAccess` dictionary and RLE paths -/

private def tagDict : DictColumn :=
  ⟨⟨[micro 0, micro 1000, micro 3599999, hour 1, micro (-1)]⟩,
   [some 0, some 1, some 2, some 3, some 4, some 3, none, none]⟩

private def viaDict : FilterAccess data :=
  .dictionary tagDict ((DictColumn.checkCodes_iff _).mp (by decide)) rfl

/-- RLE runs over the instants, so the bucket test is evaluated once per run. -/
private def viaRuns : FilterAccess data :=
  .runs [(micro 0, 1), (micro 1000, 1), (micro 3599999, 1), (hour 1, 1),
          (micro (-1), 1), (hour 1, 1), (.null, 2)] rfl

private def countVia (a : FilterAccess data) (tag : Cell) : Option Nat :=
  (a.countWhere (band tag)).map (·.val)

/-- Dictionary codes and RLE runs select the same bucket rows and reproduce the row-wise counts,
    including the empty bucket and a NULL probe. -/
theorem access_counts :
    viaDict.selectRows (band (.scalar (.num 1))) = [[hour 1], [hour 1]] ∧
    viaRuns.selectRows (band (.scalar (.num 0))) =
      [[micro 0], [micro 1000], [micro 3599999]] ∧
    buckets.map (countVia viaDict) = expectedCounts.map some ∧
    buckets.map (countVia viaRuns) = expectedCounts.map some ∧
    countVia viaDict .null = some 0 ∧
    buckets.map (countVia viaDict) == buckets.map indexedCount := by
  native_decide

/-! ## The grouped COUNT(*) root against the hand-written histogram -/

private def bucketSpec : Grouping :=
  { keys := [.call (.dateBucket span) (.col 0) (.lit .null)], calls := [{fn := .count}] }

private def histogramRoot : Graph := [.aggregate bucketSpec 0, .scan "logs"]

/-- The histogram root computes the hand-written table; each probed bucket root's count is the
    matching row of that table, and the NULL group of two rows is a real group that no range read
    produces. -/
theorem histogram :
    bucketSpec.run data = expectedHistogram ∧
    ((expectedHistogram.map fun r => r.atCol 1).filterMap fun c => (integer c).map Int.toNat) =
      [3, 2, 1, 2] ∧
    (buckets.map fun tag =>
        (bucketSpec.run data).filter (fun r => r.atCol 0 == tag) |>.map (fun r => r.atCol 1)) =
      [[.scalar (.num 1)], [.scalar (.num 3)], [.scalar (.num 2)], []] ∧
    buckets.map (fun tag => (bucketTags 0 span tag data).map List.length) =
      [some 1, some 3, some 2, some 0] ∧
    bucketTags 0 span .null data = none ∧
    (bucketSpec.run data).filter (fun r => r.atCol 0 == .null) = [[.null, .scalar (.num 2)]] := by
  native_decide

/-! ## Multi-root plan shape, schemas, execution and the optimizer path -/

private def input : MultiRoot := ⟨histogramRoot, [0, 1, 0]⟩

private def logsDB : DB := fun name => if name == "logs" then data else []

private def sources : Schemas :=
  fun name => if name == "logs" then some [.scalar .timestamp] else none

/-- Plan facts: the repeated histogram root over one shared scan, the per-root schemas in root
    order, and the executed tables with duplicates and early empty data preserved. -/
theorem plan_facts :
    input.roots = [0, 1, 0] ∧
    input.graph.length = 2 ∧
    input.validate sources = some [[.number, .number], [.scalar .timestamp], [.number, .number]] ∧
    input.eval logsDB = [expectedHistogram, data, expectedHistogram] ∧
    (input.eval logsDB).map List.length = [4, 8, 4] ∧
    (MultiRoot.eval (fun _ => []) input).map List.length = [0, 0, 0] ∧
    buckets.map (fun tag => (bucketTags 0 span tag data).getD []) = expectedReads ∧
    buckets.map indexedCount = expectedCounts.map some := by
  native_decide

private def opt : Optimizer :=
  { stats := { rows := fun _ => 8, selectivity := fun _ => 1000 },
    registry := standardRegistry }

private def request (strategy : Strategy) : OptimizationRequest :=
  { plan := input, sources, strategy }

/-- The optimizer's selected plan over the supplied registry: the topic has no registered rule, so
    with both the empty rule set and whatever the registry offers the histogram plan survives,
    keeps its price and executes to the expected tables. -/
private def check (strategy : Strategy) : Bool := Id.run do
  let some r := opt.optimize (request strategy) | return false
  let out := r.execute logsDB {}
  return r.plan == input && out == [expectedHistogram, data, expectedHistogram] &&
    out.length == 3 && r.cost == opt.objective r.plan r.policy &&
    r.plan.validate sources == some [ [.number, .number], [.scalar .timestamp],
                                      [.number, .number] ]

set_option maxHeartbeats 2000000 in
#guard check .exact
#guard check (.bounded 1)
#guard check (.hep 1)

/-- Sanity on the fixture itself: the histogram has one row per distinct bucket tag and the
    probed per-bucket reads match it. -/
theorem fixture_self_check :
    (bucketSpec.run data).length = 4 ∧
    (bucketSpec.run data).map (fun r => r.atCol 0) = expectedHistogram.map (·.atCol 0) ∧
    expectedReads.length = buckets.length ∧
    (buckets.zip expectedCounts).all (fun e => (bucketTags 0 span e.1 data).map List.length == some e.2)
      = true := by
  native_decide

end SummonDB.Tests.Coverage.ColDateTruncQueryTags
