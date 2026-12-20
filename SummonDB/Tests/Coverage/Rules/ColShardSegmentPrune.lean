import SummonDB.Storage.Access
import SummonDB.Verification.Coverage

/-!
## `col.shard-segment-prune` — shard / segment summaries pruned before subordinate groups

-- GAP: production `SummonDB` registers no rule whose id is `"col.shard-segment-prune"`
-- (the identifier appears only in the topic catalogue and in the documentation comment of
-- `SummonDB/Storage/Columnar/LateMaterialize.lean`), and no node kind models shard
-- routing, time chunks, or coordinator-to-worker dispatch.  So no optimizer rewrite shape
-- and no cost improvement can be pinned for this topic, and no `Evidence` entry is claimed
-- here.

The closest *real* production primitive is `SummonDB.Storage.Partition`: a coarse
`summary : Segment` certificate plus subordinate `groups : List Segment` whose
concatenation equals the summary rows.  `Partition.scan` evaluates the query predicate
against the summary first (`decideSegment part.summary p`) and, on `.skip`, returns `[]`
without touching any subordinate group; on `.acceptAll` it returns the summary rows with
no residual pass; only on `.residual q` does it descend to `scanSegments q part.groups`
or a certified suffix index.  That is exactly the contract this topic names — "apply
shard summaries before touching subordinate segment groups" — and it is exercised below
through the real `Optimizer.optimize`, a real `Execution` catalog backend, certified
`Segment` / `ColZoneMap` metadata and measured pruning telemetry.
-/

namespace SummonDB.Tests.Coverage.ColShardSegmentPrune
open DAG SummonDB.Storage Verification

/-! ### Catalog metadata: shards as certified segment summaries -/

/-- Shard A router keys `[1, 3]` with a duplicated row and a NULL. -/
private def shardRowsA : Table := [[1], [3], [3], [.null]]
/-- Shard B router keys `[7, 9]`, disjoint from shard A. -/
private def shardRowsB : Table := [[7], [9]]
/-- All-NULL shard: `bounds = none`, only NULLs. -/
private def shardRowsNull : Table := [[.null], [.null]]

private def shardA : Segment := Segment.ofRows shardRowsA [0] 128
private def shardB : Segment := Segment.ofRows shardRowsB [0] 64
private def shardNull : Segment := Segment.ofRows shardRowsNull [0] 32

/-- Routing predicate on the shard key: `router_key > 5`. -/
private def shardPred : Pred := .gt (.col 0) (.lit 5)

/-- Boundary predicate no shard can satisfy: `router_key > 9`. -/
private def impossible : Pred := .gt (.col 0) (.lit 9)

/-- Hand-built subordinate shard groups for each shard summary. -/
private def partA : Partition :=
  ⟨shardA, Segment.ofRows_valid _ _ _,
   [Segment.ofRows [[1], [3]] [0], Segment.ofRows [[3], [.null]] [0]],
   rfl, by simp [Segment.ofRows_valid], none⟩
private def partB : Partition :=
  ⟨shardB, Segment.ofRows_valid _ _ _,
   [Segment.ofRows [[7]] [0], Segment.ofRows [[9]] [0]],
   rfl, by simp [Segment.ofRows_valid], none⟩

private def shards : List Partition := [partA, partB]
private def shardSegs : List Segment := [shardA, shardB]
private def shardRows : Table := concatSegments shardSegs

/-- Stale catalog metadata: its zone map omits the duplicated row and misstates `nullCount`,
so the certificate check rejects it and the checked scan falls back to exact filtering. -/
private def staleShard : Segment :=
  { rows := [[1], [3], [3], [.null]]
    zones := [(0, { bounds := some (.num 1, .num 2), hasNull := true, rowCount := 3,
                    nullCount := 1 })]
    byteSize := 128 }

/-! ### 1. Certified zone-map metadata: shards, empties, NULLs, near misses -/

set_option maxHeartbeats 2000000 in
theorem zoneMap_sound :
    (∀ (col : Nat) (rows : Table) (zm : ColZoneMap),
      ColZoneMap.ofRows col rows = some zm → zm.Valid col rows ∧ zm.ValidCounts col rows) ∧
    ∀ (seg : Segment), seg.Valid →
      ∀ (col : Nat) (zm : ColZoneMap), seg.zone? col = some zm → zm.Valid col seg.rows := by
  refine ⟨fun col rows zm h => ⟨ColZoneMap.ofRows_valid col rows zm h,
      ColZoneMap.ofRows_counts col rows zm h⟩,
    fun seg hvalid col zm hzone => Segment.zone?_valid hvalid hzone⟩

/-- Concatenating the shard summaries preserves shard order, the duplicate row and NULLs. -/
theorem segment_concat_rows :
    concatSegments shardSegs = [[1], [3], [3], [.null], [7], [9]] := by
  decide +kernel

theorem segment_ofRows_valid :
    shardA.Valid ∧ shardB.Valid ∧ shardNull.Valid ∧
    shardA.check = true ∧ shardB.check = true ∧ shardNull.check = true := by
  simp [shardA, shardB, shardNull, Segment.ofRows_valid, Segment.check_iff_valid]

/-- `ColZoneMap.ofRows` certifies the empty shard, both non-empty shards and the all-NULL
shard (including that its bounds are `none` and `hasNull` is set). -/
theorem zoneMap_checked_shards :
    (ColZoneMap.ofRows 0 []).map (fun zm => zm.check 0 []) = some true ∧
    (ColZoneMap.ofRows 0 shardRowsA).map (fun zm => zm.check 0 shardRowsA) = some true ∧
    (ColZoneMap.ofRows 0 shardRowsB).map (fun zm => zm.check 0 shardRowsB) = some true ∧
    (ColZoneMap.ofRows 0 shardRowsNull).map
        (fun zm => zm.check 0 shardRowsNull && zm.bounds.isNone && zm.hasNull) = some true := by
  decide +kernel

theorem zoneMap_counts_checked :
    (ColZoneMap.ofRows 0 shardRowsA).map
        (fun zm => zm.checkCounts 0 shardRowsA && zm.rowCount == 4 && zm.nullCount == 1) =
      some true ∧
    (ColZoneMap.ofRows 0 shardRowsB).map
        (fun zm => zm.checkCounts 0 shardRowsB && zm.rowCount == 2 && zm.nullCount == 0) =
      some true ∧
    (ColZoneMap.ofRows 0 []).map (fun zm => zm.rowCount == 0 && zm.nullCount == 0) = some true := by
  decide +kernel

/-- Near misses: bounds that exclude a shard's own rows do not certify it, an all-NULL shard
rejects a `hasNull = false` certificate, and a count certificate that under-counts the
duplicated row is rejected. -/
theorem empty_and_bad_certificates :
    (({ bounds := some (.num 7, .num 9), hasNull := false, rowCount := 4, nullCount := 1 } :
        ColZoneMap).check 0 shardRowsA = false) ∧
    (({ bounds := none, hasNull := false, rowCount := 2, nullCount := 0 } : ColZoneMap).check 0
        shardRowsNull = false) ∧
    (({ bounds := some (.num 1, .num 2), hasNull := true, rowCount := 3, nullCount := 0 } :
        ColZoneMap).checkCounts 0 shardRowsA = false) := by
  decide +kernel

/-! ### 2. Shard summaries prune before any subordinate group is touched -/

#guard decideSegment partA.summary (.gt (.col 0) (.lit 3)) == .skip
#guard decideSegment partA.summary impossible == .skip
#guard decideSegment partB.summary shardPred == .acceptAll
#guard decideSegment partA.summary shardPred == .skip
#guard decideSegment partA.summary (.isNull (.col 0)) == .residual (.isNull (.col 0))
#guard decideSegment partB.summary (.isNull (.col 0)) == .skip
#guard decideSegment partA.summary (.eq (.col 0) (.lit .null)) == .skip
#guard decideSegment shardNull impossible == .skip
#guard decideSegment shardNull (.isNull (.col 0)) == .acceptAll

-- A summary-level skip yields no rows at all; shard B needs no residual pass.
#guard partA.scan impossible == []
#guard partB.scan impossible == []
#guard partB.scan shardPred == [[7], [9]]
#guard partA.scan shardPred == []
#guard partA.scan (.isNull (.col 0)) == [[.null]]
#guard partB.scan (.isNull (.col 0)) == []

-- Pruning composes over all shards and over the flat segment scan with checked fallback.
#guard (shards.flatMap (fun part => part.scan shardPred)) == [[7], [9]]
#guard (shards.flatMap (fun part => part.scan impossible)) == []
#guard scanSegments shardPred shardSegs == [[7], [9]]
#guard scanSegmentsChecked shardPred shardSegs == [[7], [9]]
#guard scanSegmentsChecked impossible [shardA, shardB, shardNull] == []
#guard shards.flatMap (·.summary.rows) == shardRows

-- Stale metadata: rejected by the certificate check, and the checked scan falls back to
-- exact filtering instead of trusting the summary.
#guard staleShard.check == false
#guard scanSegmentChecked shardPred staleShard == staleShard.rows.filter (test shardPred)

/-- Pruning telemetry: shard summaries skip whole shards, so a satisfiable predicate leaves
skipped rows, and the measured output always equals the exact residual filter. -/
theorem pruning_metrics_regression :
    (scanSegmentsWithMetrics shardPred shardSegs).1 = [[7], [9]] ∧
    (scanSegmentsWithMetrics shardPred shardSegs).2.segmentsTotal = 2 ∧
    (scanSegmentsWithMetrics shardPred shardSegs).2.segmentsSkipped = 1 ∧
    (scanSegmentsWithMetrics shardPred shardSegs).2.segmentsAcceptedAll = 1 ∧
    (scanSegmentsWithMetrics shardPred [shardA, shardB, shardNull]).2.segmentsSkipped = 2 ∧
    (scanSegmentsWithMetrics shardPred [shardA, shardB, shardNull]).1 = [[7], [9]] ∧
    (∀ (segs : List Segment), (∀ s ∈ segs, s.Valid) →
        (scanSegmentsWithMetrics shardPred segs).1 =
          (concatSegments segs).filter (test shardPred)) ∧
    (∀ (segs : List Segment),
        (scanSegmentsWithMetrics shardPred segs).2.rowsTotal =
          (scanSegmentsWithMetrics shardPred segs).2.rowsSkipped +
            (scanSegmentsWithMetrics shardPred segs).2.rowsAcceptedAll +
            (scanSegmentsWithMetrics shardPred segs).2.rowsResidualEvaluated) ∧
    (scanSegmentsWithMetrics shardPred shardSegs).2.rowsSkipped = 4 ∧
    (scanSegmentsWithMetrics shardPred shardSegs).2.bytesSkipped = 128 ∧
    (scanSegmentsWithMetrics shardPred shardSegs).2.bytesTotal = 192 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    fun segs hvalid => scanSegmentsWithMetrics_eq_filter shardPred segs hvalid,
    fun segs => scanSegmentsWithMetrics_rows_partition shardPred segs,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Every shard `Partition.scan` equals the exact residual filter over its summary rows, so a
pruned shard contributes nothing to any consumer while the duplicate row of shard A is kept. -/
theorem partition_scan_regression :
    (∀ (part : Partition) (p : Pred), part.scan p = part.summary.rows.filter (test p)) ∧
    (∀ (segs : List Segment), (∀ s ∈ segs, s.Valid) →
        scanSegments shardPred segs = (concatSegments segs).filter (test shardPred)) ∧
    (∀ (segs : List Segment),
        scanSegmentsChecked impossible segs = (concatSegments segs).filter (test impossible)) ∧
    decideSegment partA.summary shardPred = .skip ∧
    decideSegment partB.summary shardPred = .acceptAll ∧
    decideSegment partA.summary impossible = .skip ∧
    shardRows.filter (test shardPred) = [[7], [9]] ∧
    (shardRows.filter (test shardPred)).length = 2 := by
  refine ⟨fun part p => Partition.scan_correct part p, scanSegments_eq_filter shardPred,
    scanSegmentsChecked_eq_filter impossible, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

/-! ### 3. The pruned shard plan through the real production optimizer -/

/-- The catalog-pruned plan: two consumers read the shared shard scan through different
predicates, and the root list `[0, 1, 0]` keeps a duplicated root to pin root count and
order preservation. -/
private def graph : Graph :=
  [ .filter shardPred 1,
    .filter (.isNull (.col 0)) 0,
    .scan "shards" ]

private def input : MultiRoot := ⟨graph, [0, 1, 0]⟩

/-- The `"shards"` scan: shard A rows, shard B rows and a NULL tail, with duplicates. -/
private def data : DB := fun name =>
  if name == "shards" then [[1], [3], [3], [.null], [7], [9], [.null]] else []

private def expectedGt : Table := [[7], [9]]
private def expectedNull : Table := [[.null], [.null]]
private def expectedRows : List Table := [expectedGt, expectedNull, expectedGt]

private def sources : Schemas := fun _ => some [.number]

private def allIds : List String := standardRegistry.rules.map (·.id)

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy, physicalDepth := some 0,
    disabled := if enabled then [] else allIds }

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 } }

#guard input.validate sources == some [[.number], [.number], [.number]]
#guard input.eval data == expectedRows
#guard (input.eval data).length == input.roots.length

/-- A backend that serves only a certified partition catalog, so `r.execute` runs the real
`FilterAccess.partitions` / `Partition.scan` pruning path rather than a default backend. -/
private def catalogBackend : Execution where
  encoded t :=
    if h : shardRows = t then some (.partitions shards h) else none

#guard (catalogBackend.encoded shardRows).isSome
#guard (catalogBackend.encoded shardRowsA).isNone
#guard (FilterAccess.partitions shards rfl : FilterAccess shardRows).selectRows impossible == []
#guard (FilterAccess.partitions shards rfl : FilterAccess shardRows).selectRows shardPred ==
    [[7], [9]]

/-- The optimizer is really invoked for every strategy; the all-disabled configuration must
return the input plan unchanged.  No cheaper plan is claimed: production registers no rule
for this topic id. -/
private def check (strategy : Strategy) (enabled : Bool) (backend : Execution) : Bool :=
  Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let some off := opt.optimize (request strategy false) | return false
  let rows := input.eval data
  return off.plan == input && off.cost == opt.objective input &&
    r.plan.validate sources == input.validate sources &&
    r.cost ≤ opt.objective input &&
    off.execute data backend == rows && r.execute data backend == rows &&
    r.execute data backend == expectedRows

#guard check .exact true {}
#guard check (.bounded 1) true {}
#guard check (.hep 1) true {}
#guard check .exact false {}
#guard check .exact true catalogBackend
#guard check (.bounded 1) true catalogBackend
#guard check (.hep 1) true catalogBackend
#guard check .exact false catalogBackend

/-- Independent, hand-written expected tables at each root for the pruned shard plan. -/
private def expectedTables : List Table := [expectedGt, expectedNull, expectedGt]

set_option maxRecDepth 8192 in
/-- The pinned rewrite shape: production registers no rule for this topic, so the optimizer
must return the input plan at every strategy while the pruned shard semantics stay exact. -/
theorem concrete_regression :
    (∀ (strategy : Strategy) (enabled : Bool),
      (request strategy enabled).plan.eval data = expectedTables) ∧
    ("col.shard-segment-prune" ∈ standardRegistry.rules.map (·.id)) = false ∧
    (request .exact true).disabled = [] ∧
    (request .exact false).disabled.length = standardRegistry.rules.length ∧
    decideSegment partA.summary shardPred = .skip ∧
    decideSegment partB.summary impossible = .skip ∧
    (ColZoneMap.ofRows 0 shardRowsA).map (fun zm => zm.rowCount) = some 4 ∧
    shardRows.filter (test impossible) = [] ∧
    (shardRows.filter (test (.isNull (.col 0)))).length = 1 ∧
    (scanSegmentsWithMetrics shardPred shardSegs).2.segmentsSkipped = 1 := by
  refine ⟨fun strategy enabled => ?_, by decide +kernel, by decide +kernel, by simp [request, allIds],
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  simp [request, input]; decide

theorem concrete_near_miss :
    (({ bounds := some (.num 7, .num 9), hasNull := false, rowCount := 4, nullCount := 1 } :
        ColZoneMap).check 0 shardRowsA = false) ∧
    (({ bounds := none, hasNull := false, rowCount := 2, nullCount := 0 } : ColZoneMap).check 0
        shardRowsNull = false) ∧
    decideSegment partA.summary (.isNull (.col 0)) = .residual (.isNull (.col 0)) ∧
    decideSegment partB.summary shardPred = .acceptAll ∧
    (catalogBackend.encoded shardRowsA).isNone ∧
    staleShard.check = false := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end SummonDB.Tests.Coverage.ColShardSegmentPrune
