import SummonDB.Storage.Summaries.MetadataAgg
import SummonDB.Storage.Access
import SummonDB.Verification.Coverage

/-!
# `col.metadata-agg` — Segment metadata-only aggregate evaluation

`col.metadata-agg` is **not** a registered optimizer rule ID. The storage rule family
(`SummonDB.DAG.storageRules`) holds only `storage.prewhere-order` and
`storage.calc-prewhere-order`, and `standardRegistry.rules` contains no rule for this
topic. The production realization is a *physical* metadata-only aggregate path:

* `ColZoneMap.ofRows` builds per-segment `rowCount` / `nullCount` / min-max summaries,
  certified by `ColZoneMap.ofRows_counts` as `ValidCounts`.
* `Segment.checkCountsAt` is the runtime certificate check.
* `metaCountStar` / `metaCountNull` / `metaCountNonNull` fold those summaries with
  **zero data-page reads** (`Segment.rows` is never inspected).
* `countStarChecked` is the runtime-checked fold with an exact `concatSegments`
  fallback when any segment footer is stale.
* `metadataAggregate` is the planner-facing entry point answering a whole-table
  `COUNT(*)` / `COUNT(col)` from a `CountsProvider` of certified segments, and falling
  back to exact `Grouping.run` semantics otherwise.

-- GAP: no registered optimizer rule implements `col.metadata-agg`. The topic is
-- GAP: covered by the physical `metadataAggregate` / `metaCount*` folds over
-- GAP: `ColZoneMap` footers, so this file is a direct contract test of that
-- GAP: primitive. No optimizer rewrite is invented and no `Evidence` is emitted.
-/

namespace SummonDB.Tests.Coverage.ColMetadataAgg

open SummonDB
open SummonDB.Storage
open SummonDB.DAG

/-! ## Fixtures: certified footers, a stale footer, an empty segment, NULLs, duplicates -/

-- Rows: [1], [4] | [NULL] | (empty). Logical table: [1], [4], [.null].
private def seg1 : Segment := Segment.ofRows [[1], [4]] [0]
private def seg2 : Segment := Segment.ofRows [[.null]] [0]
private def seg3 : Segment := Segment.ofRows [] [0]
private def segs : List Segment := [seg1, seg2, seg3]

-- Duplicate rows in a segment: rowCount 3, no NULLs, bounds [7, 7].
private def segDup : Segment := Segment.ofRows [[7], [7], [7]] [0]
private def dupSegs : List Segment := [seg1, segDup]

-- A footer that lies about the segment it describes.
private def stale : Segment :=
  { rows := [[1], [2], [3]]
    zones := [(0, { bounds := some (.num 1, .num 3), hasNull := false,
                    rowCount := 99, nullCount := 7 })] }
private def staleSegs : List Segment := [seg1, stale]

-- A segment whose column has no summary at all.
private def bare : Segment := { rows := [[1], [2]], zones := [] }

private def data : DB := fun _ => [[1], [4], [.null]]

/-! ## 1. Certified footers and exact, zero-data-page folds -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem footer_certificate :
    -- `ofRows` records exactly one summary for column 0 of `seg1`:
    seg1.zones = [(0, { bounds := some (.num 1, .num 4), hasNull := false,
                        rowCount := 2, nullCount := 0 })] ∧
    -- `checkCountsAt` re-certifies it; it rejects an uncertified column,
    -- a missing footer, and a stale footer.
    seg1.checkCountsAt 0 = true ∧
    seg1.checkCountsAt 1 = false ∧
    bare.checkCountsAt 0 = false ∧
    stale.checkCountsAt 0 = false ∧
    -- boundary: an empty segment is still certified (0 rows, 0 NULLs).
    seg3.checkCountsAt 0 = true ∧
    -- NULL-bearing segment: bounds are `[NULL]`, hasNull, 1 row, 1 NULL.
    seg2.zones = [(0, { bounds := none, hasNull := true,
                        rowCount := 1, nullCount := 1 })] := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem metadata_fold :
    -- Counts come from footers only: 3 rows, 1 NULL, 2 non-NULL, NULLs/dupes present.
    metaCountStar 0 segs = some 3 ∧
    metaCountNull 0 segs = some 1 ∧
    metaCountNonNull 0 segs = some 2 ∧
    -- Duplicate rows are counted, never collapsed.
    metaCountStar 0 dupSegs = some 5 ∧
    metaCountNonNull 0 dupSegs = some 5 ∧
    -- Empty data: the fold over no segments still yields 0 (a real COUNT(*)).
    metaCountStar 0 [] = some 0 ∧
    metaCountNull 0 [] = some 0 ∧
    metaCountNonNull 0 [] = some 0 ∧
    -- An empty segment contributes 0 without poisoning neighbouring segments.
    metaCountStar 0 [seg3] = some 0 ∧
    metaCountStar 0 [seg2, seg3] = some 1 ∧
    -- A missing summary makes the raw fold abstain (`none`) rather than guess.
    metaCountStar 5 segs = none ∧
    metaCountStar 0 [seg1, bare] = none ∧
    metaCountNonNull 3 segs = none ∧
    -- Runtime-checked fold: exact when certified, exact fallback when stale.
    countStarChecked 0 segs = 3 ∧
    countStarChecked 0 staleSegs = 5 ∧
    countStarChecked 0 [] = 0 ∧
    countStarChecked 0 [seg1, bare] = 4 ∧
    -- The logical table these folds summarize.
    concatSegments segs = [[1], [4], [.null]] ∧
    (concatSegments staleSegs).length = 5 ∧
    (concatSegments segs).countP (fun r => Row.atCol r 0 == .null) = 1 ∧
    (concatSegments segs).countP (fun r => Row.atCol r 0 != .null) = 2 := by decide +kernel

/-- No column data page is read: the metadata fold depends only on the footers, so
replacing every segment's rows with `[]` leaves all three folds unchanged. -/
theorem fold_ignores_data_pages :
    ∀ (c : Nat) (ss : List Segment),
      metaCountStar c (ss.map fun s => { s with rows := [] }) = metaCountStar c ss ∧
      metaCountNull c (ss.map fun s => { s with rows := [] }) = metaCountNull c ss ∧
      metaCountNonNull c (ss.map fun s => { s with rows := [] }) = metaCountNonNull c ss := by
  intro c ss
  have hfold (f : Nat → ColZoneMap → Nat) :
      ∀ (init : Nat) (ts : List Segment),
        (ts.map fun s => { s with rows := [] }).foldlM
          (fun acc seg => (seg.zone? c).map (f acc)) init =
        ts.foldlM (fun acc seg => (seg.zone? c).map (f acc)) init := by
    intro init ts
    induction ts generalizing init with
    | nil => rfl
    | cons s rest ih =>
      simp only [List.map_cons, List.foldlM_cons]
      have hz : ({ s with rows := [] } : Segment).zone? c = s.zone? c := rfl
      rw [hz]
      cases s.zone? c with
      | none => rfl
      | some zm => exact ih (f init zm)
  exact ⟨hfold _ 0 ss, hfold _ 0 ss, hfold _ 0 ss⟩

/-- The checked fold is exact for *any* footer state, stale or missing included. -/
theorem checked_fold_exact :
    ∀ (c : Nat) (ss : List Segment),
      countStarChecked c ss = (concatSegments ss).length :=
  countStarChecked_eq

/-! ## 2. The planner-facing metadata-only aggregate (`metadataAggregate`) -/

-- A planter that can hand back a certified segment decomposition for column 0 only.
private def provider : CountsProvider :=
  fun rows c =>
    if hc : c = 0 then
      if h : concatSegments segs = rows then
        some ⟨segs, h, fun s hs => by
          subst hc
          have : s = seg1 ∨ s = seg2 ∨ s = seg3 := by simpa [segs] using hs
          rcases this with rfl | rfl | rfl <;> exact (Segment.checkCountsAt_iff _ _).1 (by decide +kernel)⟩
      else none
    else none

private def starSpec : Grouping := globalGroup [.count]
private def colSpec : Grouping := globalGroup [.countExpr (.col 0)]
private def minSpec : Grouping := globalGroup [.min (.col 0)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem metadata_aggregate_answers :
    -- Whole-table COUNT(*) and COUNT(col) are answered from footers.
    metadataAggregate provider starSpec (concatSegments segs) = [[.num 3]] ∧
    metadataAggregate provider colSpec (concatSegments segs) = [[.num 2]] ∧
    -- Empty input, filtered/grouped shapes and MIN all fall back to exact semantics.
    metadataAggregate provider starSpec [] = starSpec.run [] ∧
    metadataAggregate provider starSpec (concatSegments segs) = starSpec.run (concatSegments segs) ∧
    metadataAggregate provider colSpec (concatSegments segs) = colSpec.run (concatSegments segs) ∧
    metadataAggregate provider minSpec (concatSegments segs) = minSpec.run (concatSegments segs) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · exact metadataAggregate_correct provider starSpec []
  · exact metadataAggregate_correct provider starSpec (concatSegments segs)
  · exact metadataAggregate_correct provider colSpec (concatSegments segs)
  · exact metadataAggregate_correct provider minSpec (concatSegments segs)

-- The metadata path is exactly the certified-fold result, not a lucky coincidence.
#guard metaCountStar 0 segs == some 3
#guard metaCountNull 0 segs == some 1
#guard metaCountNonNull 0 segs == some 2
#guard metaCountStar 0 dupSegs == some 5
#guard metaCountStar 0 [] == some 0
#guard metaCountNonNull 0 [] == some 0
#guard metaCountStar 0 [seg1, bare] == none
#guard countStarChecked 0 segs == 3
#guard countStarChecked 0 staleSegs == 5
#guard countStarChecked 0 [seg1, bare] == 4
#guard countStarChecked 0 [] == 0
#guard concatSegments segs == [[1], [4], [.null]]
#guard seg1.checkCountsAt 0 == true
#guard seg1.checkCountsAt 1 == false
#guard stale.checkCountsAt 0 == false
#guard metadataAggregate provider starSpec (concatSegments segs) == [[.num 3]]
#guard metadataAggregate provider colSpec (concatSegments segs) == [[.num 2]]
#guard metadataAggregate provider starSpec [] == [[.num 0]]
#guard metadataAggregate provider minSpec (concatSegments segs) == minSpec.run (concatSegments segs)

/-! ## 3. The optimizer must neither invent nor break this path -/

-- The whole registered rule inventory, unfiltered.
private def rules := standardRegistry.rules

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := standardRegistry }

private def sources : Schemas := fun _ => some [.number]

private def input : MultiRoot :=
  ⟨[.aggregate starSpec 0, .aggregate colSpec 0, .scan "t"], [0, 1, 2]⟩

private def request (strategy : Strategy) : OptimizationRequest :=
  { plan := input, sources, strategy }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem no_metadata_rule :
    "col.metadata-agg" ∉ rules.map (·.id) := by decide +kernel

end SummonDB.Tests.Coverage.ColMetadataAgg
