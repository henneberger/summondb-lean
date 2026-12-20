import SummonDB.Optimizer
import SummonDB.Storage.Summaries.MetadataAgg
import SummonDB.Verification.Coverage

/-!
-- GAP: there is no registered optimizer rule with id `col.short-circuit-agg`
-- in `standardRegistry.rules`, so this file does not build an optimizer
-- wrapper around the metadata count primitives. The closest real production
-- primitive is the certified metadata-only counting surface in
-- `SummonDB.Storage.Summaries.MetadataAgg`: exact `COUNT(*)`, `COUNT(col)` and
-- `COUNT(*) WHERE col IS NULL` across storage segments read from certified
-- `ColZoneMap` row counts and NULL counts, with a runtime-checked fallback
-- (`countStarChecked`) when counts are stale or missing.
-/

namespace SummonDB.Tests.Coverage.ColShortCircuitAgg
open SummonDB.Storage Verification

/-- Three segments over a two-column table. Column 0 holds the group keys
(with a NULL and duplicate keys); column 1 holds a duplicated metric. -/
private def segA : Segment := Segment.ofRows [[1, 10], [1, 10], [.null, 20]] [0, 1]
private def segB : Segment := Segment.ofRows [[2, 20], [2, 20], [2, 30]] [0, 1]
private def segC : Segment := Segment.ofRows [[3, 30], [3, .null]] [0, 1]

private def segs : List Segment := [segA, segB, segC]

/-- The logical concatenation of the segments (8 rows, 1 NULL in column 0,
1 NULL in column 1). -/
private def expectedRows : Table :=
  [[1, 10], [1, 10], [.null, 20], [2, 20], [2, 20], [2, 30], [3, 30], [3, .null]]

private def emptySeg : Segment := Segment.ofRows [] [0, 1]

private def stale : Segment :=
  { rows := [[1, 10], [2, 20]]
    zones := [(0, { bounds := some (.num 1, .num 2), hasNull := false, rowCount := 0, nullCount := 0 })] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered_counts :
    -- every segment of the fixture records certified counts for column 0
    segs.all (·.checkCountsAt 0) = true ∧
    -- certified metadata `COUNT(*)`, `COUNT(*) WHERE col IS NULL`, `COUNT(col)`
    metaCountStar 0 segs = some 8 ∧
    metaCountNull 0 segs = some 1 ∧
    metaCountNonNull 0 segs = some 7 ∧
    -- column 1 has its own NULL cell and the same row count
    metaCountStar 1 segs = some 8 ∧
    metaCountNull 1 segs = some 1 ∧
    metaCountNonNull 1 segs = some 7 := by decide

theorem certified_counts_eq_exact :
    (∀ s ∈ segs, s.checkCountsAt 0 = true) →
    metaCountStar 0 segs = some (concatSegments segs).length ∧
    metaCountNull 0 segs =
      some ((concatSegments segs).countP (fun r => Row.atCol r 0 == .null)) ∧
    metaCountNonNull 0 segs =
      some ((concatSegments segs).countP (fun r => Row.atCol r 0 != .null)) := by
  intro hall
  have hv : ∀ s ∈ segs, s.ValidCountsAt 0 := fun s hs =>
    (Segment.checkCountsAt_iff s 0).1 (hall s hs)
  exact ⟨metaCountStar_eq 0 segs hv, metaCountNull_eq 0 segs hv,
    metaCountNonNull_eq 0 segs hv⟩

/-- The runtime-checked fallback agrees with the logical row count whether or
not the zone maps are certified, for any segment list. -/
theorem checked_count_star_exact (col : Nat) (ss : List Segment) :
    countStarChecked col ss = (concatSegments ss).length :=
  countStarChecked_eq col ss

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
/-- Independent regression: the fixture's certified counts agree with the
explicit table, plus the stale/missing metadata and empty-data boundaries. -/
theorem counts_boundary_regression :
    -- the explicit table: 8 rows, 1 NULL, 7 non-NULL
    (expectedRows.length, (expectedRows.countP (fun r => Row.atCol r 0 == .null)),
      (expectedRows.countP (fun r => Row.atCol r 0 != .null))) = (8, 1, 7) ∧
    concatSegments segs = [[1, 10], [1, 10], [.null, 20], [2, 20], [2, 20], [2, 30],
      [3, 30], [3, .null]] ∧
    -- certified path
    countStarChecked 0 segs = 8 ∧
    metaCountStar 0 segs = some 8 ∧
    -- empty data: certified metadata reports 0 rows, and the fallback is 0
    metaCountStar 0 [emptySeg] = some 0 ∧
    countStarChecked 0 [emptySeg] = 0 ∧
    -- stale counts: a zone map claiming zero rows must not be trusted
    metaCountStar 0 [stale] = some 0 ∧
    countStarChecked 0 [stale] = 2 ∧
    -- missing zone map for the requested column: metadata gives none, fallback is exact
    metaCountStar 5 segs = none ∧
    countStarChecked 5 segs = 8 := by decide

-- Guard-level witnesses exercising the same primitive on the fixture.
#guard metaCountStar 0 segs == some 8
#guard metaCountNull 0 segs == some 1
#guard metaCountNonNull 0 segs == some 7
#guard countStarChecked 0 segs == 8
#guard metaCountStar 0 (segs ++ [emptySeg]) == some 8
#guard countStarChecked 0 [emptySeg] == 0
#guard
  let stale : Segment := { rows := [[1, 10], [2, 20]], zones :=
    [(0, { bounds := some (.num 1, .num 2), hasNull := false, rowCount := 0, nullCount := 0 })] }
  countStarChecked 0 [stale] == 2 && metaCountStar 0 [stale] == some 0

end SummonDB.Tests.Coverage.ColShortCircuitAgg
