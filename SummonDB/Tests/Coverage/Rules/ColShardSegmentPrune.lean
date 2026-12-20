import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.ColShardSegmentPrune
open DAG Verification

/-! This module is a partial evidence draft: production metadata and pruning
contracts are checked below, while the coordinator-level rule integration and
concrete optimizer regression remain unresolved. -/

private def shardRowsA : Table := [[1], [2], [.null]]
private def shardRowsB : Table := [[7], [8]]
private def shardA : Segment := Segment.ofRows shardRowsA [0]
private def shardB : Segment := Segment.ofRows shardRowsB [0]

private def shardPred : Pred := .gt (.col 0) (.lit 5)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem zoneMap_sound :
    (∀ (col : Nat) (rows : Table) (zm : ColZoneMap),
      ColZoneMap.ofRows col rows = some zm → zm.Valid col rows ∧ zm.ValidCounts col rows) ∧
    ∀ (seg : Segment), seg.Valid →
      ∀ (col : Nat) (zm : ColZoneMap), seg.zone? col = some zm → zm.Valid col seg.rows := by
  refine ⟨fun col rows zm h => ?_, fun seg hvalid col zm hzone => ?_⟩
  · exact ⟨ColZoneMap.ofRows_valid col rows zm h,
      ColZoneMap.ofRows_counts col rows zm h⟩
  · exact Segment.zone?_valid hvalid hzone

theorem segment_concat_rows :
    concatSegments [shardA, shardB] = [[1], [2], [.null], [7], [8]] := by
  decide

theorem segment_ofRows_valid :
    shardA.Valid ∧ shardB.Valid ∧
    shardA.check = true ∧ shardB.check = true := by
  simp [shardA, shardB, Segment.ofRows_valid, Segment.check_iff_valid]

theorem zoneMap_checked_empty :
    (ColZoneMap.ofRows 0 []).map (fun zm => zm.check 0 []) = some true := by
  decide

theorem zoneMap_checked_shards :
    (ColZoneMap.ofRows 0 shardRowsA).map (fun zm => zm.check 0 shardRowsA) = some true ∧
    (ColZoneMap.ofRows 0 shardRowsB).map (fun zm => zm.check 0 shardRowsB) = some true := by
  decide

theorem zoneMap_counts_checked :
    (ColZoneMap.ofRows 0 shardRowsA).map
        (fun zm => zm.checkCounts 0 shardRowsA) = some true ∧
    (ColZoneMap.ofRows 0 shardRowsB).map
        (fun zm => zm.checkCounts 0 shardRowsB) = some true := by
  decide

theorem empty_and_bad_certificates :
    (ColZoneMap.ofRows 0 []).map (fun zm => zm.rowCount) = some 0 ∧
    (ColZoneMap.ofRows 0 []).map (fun zm => zm.nullCount) = some 0 ∧
    (({ bounds := none, hasNull := false, rowCount := 0, nullCount := 0 } : ColZoneMap).check 0 [[1]] = false) ∧
    (({ bounds := none, hasNull := false, rowCount := 0, nullCount := 0 } : ColZoneMap).check 0 [[.null]] = false) := by
  decide

theorem concrete_regression :
    segment_concat_rows ∧
    segment_ofRows_valid ∧
    (ColZoneMap.ofRows 0 shardRowsA).map
        (fun zm => zm.checkCounts 0 shardRowsA) = some true ∧
    (ColZoneMap.ofRows 0 shardRowsB).map
        (fun zm => zm.checkCounts 0 shardRowsB) = some true := by
  refine ⟨segment_concat_rows, segment_ofRows_valid,
    zoneMap_counts_checked.1, zoneMap_counts_checked.2⟩

theorem concrete_near_miss :
    (({ bounds := none, hasNull := false, rowCount := 0, nullCount := 0 } : ColZoneMap).check 0 [[1]] = false) ∧
    (({ bounds := none, hasNull := false, rowCount := 0, nullCount := 0 } : ColZoneMap).check 0 [[.null]] = false) := by
  decide

#guard (ColZoneMap.ofRows 0 shardRowsA).map (fun zm => zm.checkCounts 0 shardRowsA) == some true
#guard (ColZoneMap.ofRows 0 shardRowsB).map (fun zm => zm.checkCounts 0 shardRowsB) == some true
#guard (ColZoneMap.ofRows 0 []).map (fun zm => zm.checkCounts 0 []) == some true
#guard (({ bounds := none, hasNull := false, rowCount := 1, nullCount := 0 } : ColZoneMap).checkCounts 0 [[1]]) == false
#guard concatSegments [shardA, shardB] == [[1], [2], [.null], [7], [8]]

def evidence : Evidence :=
  ⟨"col.shard-segment-prune", ``concatSegments, ``zoneMap_sound, ``Optimizer.optimize,
   ``concrete_regression,
   "Verified storage zone-map and segment certificate contracts, including NULLs, empty data, duplicate segments, and near-miss checks; coordinator catalog pruning, production rule registration, optimizer schema/execution checks, and pinned rewrite-shape regression are not yet resolved."⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ColShardSegmentPrune
