import SummonDB.Storage.Pruning
import SummonDB.Verification.Coverage

/-!
# `col.cluster-group-prune` — contract on the closest certified storage primitive

-- GAP: `col.cluster-group-prune` is not a registered rule ID: the only storage
-- rules in `SummonDB.DAG.standardRegistry` are `storage.prewhere-order` and
-- `storage.calc-prewhere-order`, and production has no cluster-group planner
-- and no cluster-column constant folding. The closest real primitives are the
-- certified columnar segment (`Segment.ofRows`, `ColZoneMap`), the certified
-- per-segment pruning decision (`decideSegment`), exact residual execution
-- (`evalDecision`, `scanSegment`), the certified segment scans
-- (`scanSegments`, `scanSegmentsChecked`), the certified pruning telemetry
-- (`scanSegmentsWithMetrics`), and the physical hook that evaluates filter
-- nodes from certified segments (`Execution.segments`, exercised by
-- `Execution.runBatch`). Consequently no `Evidence` entry is registered for
-- this topic.
-/

namespace SummonDB.Tests.Coverage.ColClusterGroupPrune
open SummonDB.Storage

/-! ## Cluster groups: contiguous runs of a constant clustering tuple -/

/-- The segment is clustered by column `0`, and rows arrive sorted, so each
cluster group is a contiguous run of rows sharing the clustering value. -/
private def rows : Table :=
  [[1, 10], [1, 20], [5, 30], [5, 40], [9, 50]]

/-- One cluster group: the constant clustering tuple plus its row range
`[start, stop)`. -/
private def groupAt (start stop : Nat) : Table := (rows.drop start).take (stop - start)

private def g1 : Table := groupAt 0 2   -- clustering value 1
private def g2 : Table := groupAt 2 4   -- clustering value 5
private def g3 : Table := groupAt 4 5   -- clustering value 9

/-- Contiguity of equal clustering keys inside the segment. -/
private def contiguous : Bool :=
  (List.range rows.length).all fun i =>
    (List.range rows.length).all fun j =>
      if i ≤ j && rows[i]!.head! == rows[j]!.head! then
        (List.range (j - i + 1)).all fun d =>
          rows[i + d]!.head! == rows[i]!.head!
      else true

private def predAccept : Pred := .eq (.col 0) (.lit 5)
private def predReject : Pred := .eq (.col 0) (.lit 7)
/-- A residual predicate that only touches the non-clustering column. -/
private def predResidual : Pred := .gt (.col 1) (.lit 35)

private def segAll : Segment := Segment.ofRows rows [0, 1]
private def segGroup1 : Segment := Segment.ofRows g1 [0, 1]
private def segGroup2 : Segment := Segment.ofRows g2 [0, 1]
private def segGroup3 : Segment := Segment.ofRows g3 [0, 0]

private def groups : List Segment := [segGroup1, segGroup2, segGroup3]

private def selectedRows : Table := [[5, 30], [5, 40]]

/-- The answer a row-at-a-time engine must produce, computed without consulting
any pruning decision. -/
private def referenceRows (p : Pred) : Table := rows.filter (test p)

/-! ## Group-granularity pruning decisions -/

/-- A group whose constant key contradicts the filter is skipped whole; a group
whose key satisfies the filter is accepted whole; anything else stays residual. -/
theorem prune_decisions :
    contiguous = true ∧
    decideSegment segGroup1 predReject = .skip ∧
    decideSegment segGroup2 predReject = .skip ∧
    decideSegment segGroup2 predAccept = .acceptAll ∧
    decideSegment segAll predAccept = .residual predAccept ∧
    decideSegment segAll predReject = .residual predReject := by decide +kernel

/-- Pruning never changes the answer: for a certified segment, the decision plus
the exact residual evaluation agrees with plain row filtering. -/
theorem decision_eq_filter :
    evalDecision rows (decideSegment segAll predReject) = referenceRows predReject ∧
    evalDecision rows (decideSegment segAll predAccept) = referenceRows predAccept ∧
    evalDecision rows (decideSegment segAll predResidual) = referenceRows predResidual ∧
    referenceRows predReject = [] ∧
    referenceRows predAccept = selectedRows ∧
    referenceRows predResidual = [[5, 40], [9, 50]] := by decide +kernel

/-! ## Certified segment scan preserves the logical answer -/

theorem scan_eq_filter (p : Pred) (seg : Segment) (hvalid : seg.Valid) :
    scanSegment p seg = seg.rows.filter (test p) :=
  scanSegment_eq_filter p seg hvalid

theorem scans_eq_filter (p : Pred) (segs : List Segment)
    (hvalid : ∀ seg ∈ segs, seg.Valid) :
    scanSegments p segs = (concatSegments segs).filter (test p) :=
  scanSegments_eq_filter p segs hvalid

/-- The group sequence reconstructs the whole table, so segment-level pruning is
a faithful implementation of the row-level filter. -/
theorem scanSegments_whole_table :
    concatSegments groups = rows ∧
    scanSegments predAccept groups = selectedRows ∧
    scanSegments predReject groups = [] ∧
    scanSegments predResidual groups = referenceRows predResidual := by decide +kernel

/-- Unchecked pruning is unsafe on stale metadata; the checked scan is safe for
arbitrary segments because it validates the certificates first. -/
private def staleSeg : Segment :=
  { rows := [[5, 30], [9, 50]]
    zones := [(0, { bounds := some (1, 1), hasNull := false,
                    rowCount := 2, nullCount := 0 })] }

theorem stale_metadata_is_rejected :
    staleSeg.check = false ∧
    scanSegment predAccept staleSeg = [] ∧
    scanSegmentChecked predAccept staleSeg = [[5, 30]] ∧
    scanSegmentsChecked predAccept [staleSeg] = [[5, 30]] := by decide +kernel

/-- Checked scans match exact filtering even when metadata is stale. -/
theorem scanSegmentsChecked_eq_filter (p : Pred) (segs : List Segment) :
    scanSegmentsChecked p segs = (concatSegments segs).filter (test p) :=
  SummonDB.Storage.scanSegmentsChecked_eq_filter p segs

/-! ## Boundary cases: empty segment, all-NULL clustering column, unknown -/

private def emptySeg : Segment := Segment.ofRows [] [0]
private def nullSeg : Segment := Segment.ofRows [[.null, 1], [.null, 2]] [0]
private def mixedSeg : Segment := Segment.ofRows [[5, 30], [.null, 99]] [0, 1]

theorem boundaries :
    decideSegment emptySeg predAccept = .skip ∧
    decideSegment nullSeg predAccept = .skip ∧
    decideSegment nullSeg .unknown = .skip ∧
    decideSegment mixedSeg predAccept = .residual predAccept ∧
    scanSegments predAccept [emptySeg, nullSeg] = [] ∧
    scanSegmentChecked predAccept (Segment.ofRows [[5, 30], [.null, 99]] [0]) = [[5, 30]] := by
  decide +kernel

/-! ## Pruning telemetry attributes pruning to the skipped groups -/

private def acceptMetrics := scanSegmentsWithMetrics predAccept groups
private def rejectMetrics := scanSegmentsWithMetrics predReject groups

theorem telemetry :
    acceptMetrics.1 = selectedRows ∧
    acceptMetrics.2.segmentsTotal = 3 ∧
    acceptMetrics.2.segmentsSkipped = 2 ∧
    acceptMetrics.2.segmentsAcceptedAll = 1 ∧
    acceptMetrics.2.segmentsResidual = 0 ∧
    rejectMetrics.1 = [] ∧
    rejectMetrics.2.segmentsSkipped = 3 ∧
    rejectMetrics.2.rowsOutput = 0 := by decide +kernel

/-! ## The physical backend prunes through these very segments -/

private def database : DB := fun _ => rows

private def groupsValid : ∀ seg ∈ groups, seg.Valid := by
  intro seg hmem
  simp only [groups, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl <;> exact Segment.ofRows_valid _ _

theorem concat_groups : concatSegments groups = rows := by decide +kernel

/-- A backend whose `segments` hook serves the table from certified columnar
segments. `Execution.runBatch` then evaluates a `filter` node through
`scanSegments`, i.e. with intra-segment pruning instead of row-at-a-time
filtering. -/
private def segmentBackend : Execution :=
  { segments := fun t =>
      if h : t = rows then
        some ⟨groups, by rw [h]; exact ⟨concat_groups, groupsValid⟩⟩
      else none }

private def getRows (_ : Nat) : Table := rows

/-- The pruning path serves the winning step: it returns exactly the rows the
row-at-a-time reference filter returns. -/
theorem backend_agrees :
    segmentBackend.runBatch {} 0 database getRows (.filter predAccept 0) =
      referenceRows predAccept := by
  rw [Execution.runBatch_correct]
  decide +kernel

/-- No certified segments are exposed by the default backend, so the pruning
path is only taken when a provider supplies valid segments. -/
theorem default_backend_has_no_segments :
    ({} : Execution).segments rows = none := rfl

/-! ## Independent regression: group ranges, residual folding, boundaries -/

set_option maxHeartbeats 800000 in
theorem regression :
    contiguous = true ∧
    groupAt 0 2 = g1 ∧
    groupAt 2 4 = g2 ∧
    groupAt 4 5 = g3 ∧
    g1.length + g2.length + g3.length = rows.length ∧
    g1 ++ g2 ++ g3 = rows ∧
    g1.all (fun r => r.head! == 1) ∧
    g2.all (fun r => r.head! == 5) ∧
    g3.all (fun r => r.head! == 9) ∧
    referenceRows predAccept = selectedRows ∧
    referenceRows predReject = [] ∧
    referenceRows predResidual = [[5, 40], [9, 50]] ∧
    decideSegment segGroup2 predReject = .skip ∧
    decideSegment segGroup2 predAccept = .acceptAll ∧
    evalDecision g2 (decideSegment segGroup2 predResidual) = [[5, 40]] := by decide +kernel

#guard contiguous
#guard groupAt 0 2 == [[1, 10], [1, 20]]
#guard groupAt 2 4 == [[5, 30], [5, 40]]
#guard groupAt 4 5 == [[9, 50]]
#guard g1 ++ g2 ++ g3 == rows
#guard g1.length + g2.length + g3.length == 5
#guard referenceRows predAccept == selectedRows
#guard referenceRows predReject == []
#guard referenceRows predResidual == [[5, 40], [9, 50]]
#guard decideSegment segGroup1 predReject == .skip
#guard decideSegment segGroup2 predReject == .skip
#guard decideSegment segGroup2 predAccept == .acceptAll
#guard decideSegment segAll predAccept == .residual predAccept
#guard evalDecision rows (decideSegment segAll predAccept) == selectedRows
#guard evalDecision g2 (decideSegment segGroup2 predResidual) == [[5, 40]]
#guard scanSegments predAccept groups == selectedRows
#guard scanSegments predReject groups == []
#guard scanSegments predResidual groups == [[5, 40], [9, 50]]
#guard scanSegmentsChecked predReject groups == []
#guard acceptMetrics.2.segmentsSkipped == 2
#guard acceptMetrics.2.segmentsAcceptedAll == 1
#guard rejectMetrics.2.segmentsSkipped == 3
#guard decideSegment emptySeg predAccept == .skip
#guard decideSegment nullSeg predAccept == .skip
#guard scanSegments predAccept [emptySeg, nullSeg] == []
#guard decideSegment mixedSeg predAccept == .residual predAccept
#guard scanSegmentChecked predAccept (Segment.ofRows [[5, 30], [.null, 99]] [0]) == [[5, 30]]
#guard !staleSeg.check
#guard scanSegment predAccept staleSeg == []
#guard scanSegmentChecked predAccept staleSeg == [[5, 30]]
#guard segmentBackend.runBatch {} 0 database getRows (.filter predAccept 0) ==
  referenceRows predAccept
#guard (Segment.ofRows rows [0]).zone? 0 |>.isSome
#guard (Segment.ofRows rows [0]).check

end SummonDB.Tests.Coverage.ColClusterGroupPrune
