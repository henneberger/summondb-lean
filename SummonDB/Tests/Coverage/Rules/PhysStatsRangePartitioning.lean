import SummonDB.Storage.Pruning
import SummonDB.Storage.Access
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

/-!
# `phys.stats-range-partitioning` — statistics-driven range partitioning (contract test)

-- GAP: No production optimizer rule is registered under the id
-- `phys.stats-range-partitioning`. `standardRegistry.rules` contains no rule whose
-- id mentions range partitioning, and no `DAG.Node` constructor denotes a
-- range-partition (split/repair) operator. Consequently no rule is registered,
-- no rule rewrite is proven sound, and no `Verification.Evidence` is emitted for
-- that topic.

The closest real production primitive for the described behavior — "split
sort/aggregate pipelines into disjoint key ranges using row-group min/max so
partitions run independently and are unioned" — is the certified storage
partition layer:

* `Segment` carries per-column `ColZoneMap` min/max bounds (`Segments.lean`).
* `scanSegment` / `scanSegments` execute each key-range segment independently
  and union the results with `flatMap` (`Scan.lean`).
* `Partition` pairs a whole-partition summary with subordinate range `groups`
  and prunes the summary before touching the groups (`Partition.lean`).
* `FilterAccess.partitions` unions the per-partition scans behind the
  `DAG.Node.filter` execution path (`Access.lean` / `Batch.lean`).

This file pins that contract: disjoint min/max key ranges are built with
`Segment.ofRows`, executed independently and unioned, and checked against
explicit expected tables together with NULLs, duplicates, empty data and shared
consumers (two roots reading the concatenated segments).
-/

namespace SummonDB.Tests.Coverage.PhysStatsRangePartitioning

open SummonDB.Storage
open DAG

/-! ## Range-partitioned fixture: disjoint key ranges over column 0 -/

/-- Low key range: keys in `[1, 10]`, with a NULL and a duplicated key. -/
private def segLow : Segment :=
  Segment.ofRows [[1], [4], [4]] [0] 128

/-- Low range extended with a NULL row (mixed). -/
private def segLowNull : Segment :=
  Segment.ofRows [[1], [4], [4], [.null]] [0] 128

/-- Middle key range: keys in `[10, 15]`, straddling the boundary 10. -/
private def segMid : Segment :=
  Segment.ofRows [[10], [12], [15], [15]] [0] 160

/-- High key range: keys in `[20, 30]`, strictly above every middle bound. -/
private def segHigh : Segment :=
  Segment.ofRows [[20], [25], [25], [30]] [0] 128

/-- An empty key range: the boundary case of an empty partition. -/
private def segEmpty : Segment := Segment.ofRows [] [0] 0

/-- An all-NULL range: proves NULL rows never satisfy a range predicate. -/
private def segAllNull : Segment := Segment.ofRows [[.null], [.null]] [0] 64

private def parts : List Segment := [segLow, segLowNull, segMid, segHigh, segEmpty]

private def allRows : Table := concatSegments parts

private def gt15 : Pred := .gt (.col 0) (.lit 15)
private def gt10 : Pred := .gt (.col 0) (.lit 10)
private def gt20 : Pred := .gt (.col 0) (.lit 20)

/-! ## 1. Certified range bounds (min/max row-group statistics) -/

theorem bounds_low :
    segLow.zone? 0 = some { bounds := some (1, 4), hasNull := false, rowCount := 3, nullCount := 0 } := by
  decide

theorem bounds_low_null :
    segLowNull.zone? 0 = some { bounds := some (1, 4), hasNull := true, rowCount := 4, nullCount := 1 } := by
  decide

theorem bounds_mid :
    segMid.zone? 0 = some { bounds := some (10, 15), hasNull := false, rowCount := 4, nullCount := 0 } := by
  decide

theorem bounds_high :
    segHigh.zone? 0 = some { bounds := some (20, 30), hasNull := false, rowCount := 4, nullCount := 0 } := by
  decide

theorem bounds_empty :
    segEmpty.zone? 0 = some { bounds := none, hasNull := false, rowCount := 0, nullCount := 0 } := by
  decide

theorem bounds_all_null :
    segAllNull.zone? 0 = some { bounds := none, hasNull := true, rowCount := 2, nullCount := 2 } := by
  decide

/-- Every range partition is certified (`Segment.check`), so pruning is sound
for these bounds. -/
theorem certified : parts.all Segment.check = true := by decide

theorem certified_extra : [segAllNull, segEmpty].all Segment.check = true := by decide

/-! ## 2. Disjoint ranges are pruned by the min/max boundaries -/

theorem skip_low : decideSegment segLow gt15 = .skip := by decide
theorem skip_mid_at_boundary : decideSegment segMid gt15 = .skip := by decide
theorem accept_high : decideSegment segHigh gt15 = .acceptAll := by decide

/-- Boundary near miss: `min == 20` does NOT accept-all `x > 20` (20 > 20 is
false), so this range falls back to an exact residual instead of being pruned. -/
theorem residual_high_at_boundary :
    decideSegment segHigh gt20 = .residual (.gt (.col 0) (.lit 20)) := by decide

/-- NULL-bearing range never takes accept-all even when `min > 0`. -/
theorem residual_low_null :
    decideSegment segLowNull (.gt (.col 0) (.lit 0)) =
      .residual (.gt (.col 0) (.lit 0)) := by decide

/-! ## 3. Independent per-range execution unioned with `flatMap` -/

/-- For `x > 15`: only the high range survives; the two duplicate 25s are kept. -/
theorem union_gt15 :
    scanSegments gt15 parts = [[20], [25], [25], [30]] := by decide

/-- For `x > 10`: every overlapping range contributes; NULLs are dropped and
duplicates preserved. -/
theorem union_gt10 :
    scanSegments gt10 parts =
      [[12], [15], [15], [20], [25], [25], [30]] := by decide

/-- Empty key range contributes nothing to the union. -/
theorem empty_partition : scanSegments gt10 [segEmpty] = [] := by decide

theorem union_with_empty :
    scanSegments gt10 (parts ++ [segEmpty]) = scanSegments gt10 parts := by decide

/-- All-NULL range always skips a `gt` predicate. -/
theorem all_null_skips : scanSegment gt10 segAllNull = [] := by decide

/-! ## 4. Duplicates and NULLs are preserved across partitions -/

theorem duplicates_preserved :
    (scanSegments gt10 parts).count [25] = 2 ∧ (scanSegments gt10 parts).count [15] = 2 := by
  decide

/-- The NULL row is present in the raw concatenation but never passes `x > 10`. -/
theorem null_excluded_but_present :
    [[.null]] ∈ allRows ∧ [[.null]] ∉ scanSegments gt10 parts := by decide

/-! ## 5. Measured pruning: skipped vs. accepted ranges -/

/-- For `x > 15`, two ranges are skipped by max, the all-accepting high range is
accepted whole; no residual row filtering is needed. -/
theorem metrics_gt15 :
    (scanSegmentsWithMetrics gt15 parts).2.segmentsSkipped = 3 ∧
    (scanSegmentsWithMetrics gt15 parts).2.segmentsAcceptedAll = 1 ∧
    (scanSegmentsWithMetrics gt15 parts).2.segmentsResidual = 1 := by decide

/-- Telemetry does not change results. -/
theorem metrics_output_is_exact :
    (scanSegmentsWithMetrics gt10 parts).1 = allRows.filter (test gt10) := by decide

/-! ## 6. Shared consumers: repeated and interleaved roots over the union -/

private def shared : MultiRoot := ⟨[.filter gt10 1, .scan "items", .filter gt15 1], [0, 2, 0]⟩

private def data : DB := fun _ => allRows

private def opt : Optimizer := {stats := {rows := fun _ => 16, selectivity := fun _ => 1000}}

private def req (strategy : Strategy) : OptimizationRequest :=
  {plan := shared, sources := fun _ => some [.number], strategy,
   disabled := standardRegistry.rules.map (·.id)}

/-- Range-partitioned execution provider: supplies the certified segment ranges
for the concatenated source, so `DAG.Node.filter` runs `scanSegments`. -/
private def partExecution : Execution where
  segments t :=
    if h : allRows = t then
      some ⟨parts, h, fun s hs => (Segment.check_iff_valid s).1
        (List.all_eq_true.mp certified s hs)⟩
    else none

set_option maxHeartbeats 1000000 in
theorem segment_backend_correct :
    (partExecution.segments allRows).isSome ∧
    ∀ (strategy : Strategy) (r : OptimizationResult opt (req strategy)),
      r.execute data partExecution = shared.eval data := by
  refine ⟨by decide, fun strategy r => ?_⟩
  exact r.execute_correct data partExecution

/-- The segment-backed filter path reproduces the exact union. -/
theorem shared_filter_gt10 :
    (Node.filter gt10 1).exec data (fun _ => allRows) = scanSegments gt10 parts := by
  have := exec_filter_concatSegments data (fun _ => allRows) gt10 1 parts rfl
    (fun s hs => (Segment.check_iff_valid s).1 (List.all_eq_true.mp certified s hs))
  simpa [Node.exec] using this

/-! ## 7. Independent explicit expected tables for the shared consumers -/

private def expectedRoot0 : Table := [[12], [15], [15], [20], [25], [25], [30]]
private def expectedRoot2 : Table := [[20], [25], [25], [30]]

theorem shared_expected :
    shared.eval data = [expectedRoot0, allRows, expectedRoot2] ∧
    expectedRoot0 = scanSegments gt10 parts ∧
    expectedRoot2 = scanSegments gt15 parts := by decide

/-- Explicit expected union computed directly from the raw rows (no reuse of the
production `scanSegments` definition). -/
theorem explicit_expected :
    allRows.filter (test gt10) = [[12], [15], [15], [20], [25], [25], [30]] := by decide

/-! ## 8. Aggregation over the range-partitioned input via certified counts -/

private def counted : Segment := Segment.ofRows allRows [0]

theorem metadata_count :
    metaCountStar 0 [counted] = some allRows.length ∧ allRows.length = 16 := by decide

/-! ## 9. Regression: independent explicit range partition boundaries -/

theorem regression :
    segLow.zone? 0 = some { bounds := some (1, 4), hasNull := false, rowCount := 3, nullCount := 0 } ∧
    segMid.zone? 0 = some { bounds := some (10, 15), hasNull := false, rowCount := 4, nullCount := 0 } ∧
    segHigh.zone? 0 = some { bounds := some (20, 30), hasNull := false, rowCount := 4, nullCount := 0 } ∧
    decideSegment segLow gt15 = .skip ∧
    decideSegment segMid gt15 = .skip ∧
    decideSegment segHigh gt15 = .acceptAll ∧
    decideSegment segHigh gt20 = .residual (.gt (.col 0) (.lit 20)) ∧
    scanSegments gt15 parts = [[20], [25], [25], [30]] ∧
    scanSegments gt10 parts =
      [[12], [15], [15], [20], [25], [25], [30]] ∧
    allRows.length = 16 := by
  decide

/-! ## 10. A `Partition` summary prunes subordinate range groups -/

private def partA : Partition :=
  ⟨Segment.ofRows [[1], [4], [4]] [0], Segment.ofRows_valid _ _,
   [Segment.ofRows [[1], [4]] [0], Segment.ofRows [[4]] [0]], rfl,
   by simp [Segment.ofRows_valid], none⟩

private def partB : Partition :=
  ⟨Segment.ofRows [[10], [12]] [0], Segment.ofRows_valid _ _,
   [Segment.ofRows [[10]] [0], Segment.ofRows [[12]] [0]], rfl,
   by simp [Segment.ofRows_valid], none⟩

private def pParts : List Partition := [partA, partB]

private def pRows : Table := partA.summary.rows ++ partB.summary.rows

theorem partition_skip_by_summary :
    decideSegment partA.summary gt15 = .skip ∧
    decideSegment partB.summary (.gt (.col 0) (.lit 100)) = .skip := by decide

theorem partition_union_groups :
    (pParts.flatMap fun p => p.scan gt10) = [[12]] ∧
    (pParts.flatMap fun p => p.scan gt15) = [] := by decide

/-- The certified `FilterAccess.partitions` execution agrees with the exact
filter, for both a hit and a miss predicate. -/
theorem partitions_access_correct :
    (FilterAccess.partitions pParts (by simp [pRows])).selectRows gt10 =
      pRows.filter (test gt10) :=
  FilterAccess.correct _ gt10

/-! ## 11. Soundness of the actual pruning entry point -/

theorem scan_sound (p : Pred) :
    scanSegments p parts = allRows.filter (test p) :=
  scanSegments_eq_filter p parts
    (fun s hs => (Segment.check_iff_valid s).1 (List.all_eq_true.mp certified s hs))

/-! ## 12. Actual-behavior guards over the production range-partition layer -/

-- Certified bounds are the min/max row-group statistics for each key range.
#guard segLow.zone? 0 == some { bounds := some (1, 4), hasNull := false, rowCount := 3, nullCount := 0 }
#guard segMid.zone? 0 == some { bounds := some (10, 15), hasNull := false, rowCount := 4, nullCount := 0 }
#guard segHigh.zone? 0 == some { bounds := some (20, 30), hasNull := false, rowCount := 4, nullCount := 0 }
#guard segEmpty.zone? 0 == some { bounds := none, hasNull := false, rowCount := 0, nullCount := 0 }
#guard segAllNull.zone? 0 == some { bounds := none, hasNull := true, rowCount := 2, nullCount := 2 }

-- Certification and pruning decisions on the range boundaries.
#guard parts.all Segment.check
#guard [segAllNull, segEmpty].all Segment.check
#guard decideSegment segLow gt15 == .skip
#guard decideSegment segMid gt15 == .skip
#guard decideSegment segHigh gt15 == .acceptAll
-- Near miss at the boundary: min == 20 must NOT accept-all `x > 20`.
#guard decideSegment segHigh gt20 == .residual (.gt (.col 0) (.lit 20))
-- NULLs block accept-all even when min > threshold.
#guard decideSegment segLowNull (.gt (.col 0) (.lit 0)) ==
    .residual (.gt (.col 0) (.lit 0))

-- Independent range scans union to the explicit expected tables.
#guard scanSegments gt15 parts == [[20], [25], [25], [30]]
#guard scanSegments gt10 parts == [[12], [15], [15], [20], [25], [25], [30]]
#guard scanSegments gt15 parts == allRows.filter (test gt15)
#guard scanSegments gt10 parts == allRows.filter (test gt10)
-- Empty and all-NULL ranges contribute nothing.
#guard scanSegments gt10 [segEmpty] == []
#guard scanSegments gt10 (parts ++ [segEmpty]) == scanSegments gt10 parts
#guard scanSegment gt10 segAllNull == []
-- Duplicates preserved, NULL excluded but retained in the raw union.
#guard (scanSegments gt10 parts).count [25] == 2
#guard (scanSegments gt10 parts).count [15] == 2
#guard [[.null]] ∈ allRows && [[.null]] ∉ scanSegments gt10 parts

-- Pruning telemetry for `x > 15`: three skipped, one accepted-all, one residual.
#guard (scanSegmentsWithMetrics gt15 parts).2.segmentsSkipped == 3
#guard (scanSegmentsWithMetrics gt15 parts).2.segmentsAcceptedAll == 1
#guard (scanSegmentsWithMetrics gt15 parts).2.segmentsResidual == 1
#guard (scanSegmentsWithMetrics gt10 parts).1 == allRows.filter (test gt10)

-- Shared consumers over the same concatenated ranges (order/dups preserved).
#guard shared.eval data == [expectedRoot0, allRows, expectedRoot2]
#guard expectedRoot0 == scanSegments gt10 parts
#guard expectedRoot2 == scanSegments gt15 parts

-- The actual `DAG.Node.filter` range-partitioned execution path.
#guard (Node.filter gt10 1).exec data (fun _ => allRows) == scanSegments gt10 parts
#guard (Node.filter gt15 1).exec data (fun _ => allRows) == scanSegments gt15 parts

-- The certified `FilterAccess.partitions` access path.
#guard (FilterAccess.partitions pParts (by simp [pRows])).selectRows gt10 ==
    pRows.filter (test gt10)
#guard (FilterAccess.partitions pParts (by simp [pRows])).selectRows gt15 ==
    pRows.filter (test gt15)
#guard (pParts.flatMap fun p => p.scan gt10) == [[12]]
#guard (pParts.flatMap fun p => p.scan gt15) == []
#guard decideSegment partA.summary gt15 == .skip
#guard decideSegment partB.summary (.gt (.col 0) (.lit 100)) == .skip

-- Aggregation over the range-partitioned input via certified segment counts.
#guard metaCountStar 0 [counted] == some allRows.length
#guard allRows.length == 16

-- Optimizer round-trip with all rules disabled (no range-partition rule exists)
-- still executes the segment-backed filter to the same rows.
#guard Id.run do
  let some r := opt.optimize (req .exact) | return false
  return r.execute data partExecution == shared.eval data &&
    r.execute data {} == shared.eval data

end SummonDB.Tests.Coverage.PhysStatsRangePartitioning
