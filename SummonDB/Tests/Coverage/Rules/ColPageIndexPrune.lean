import SummonDB.Optimizer
import SummonDB.Verification.Coverage
import SummonDB.Storage.Pruning
import SummonDB.Storage.Columnar.LateMaterialize

/-!
# Page/granule skipping by zone summaries

`-- GAP:` no registered rewrite rule implements column page/granule pruning. The
suite's topic id for it appears in production only as prose in
`SummonDB/Storage/Columnar/LateMaterialize.lean` and as an inventory string;
`Rules/Storage/Registry.lean` and `Rules/Access/Registry.lean` register only prewhere
ordering, and filtering `standardRegistry.rules` by that id yields the empty list
(proved below as `topicAbsent`). So no `Verification.Evidence` entry is emitted — that
would certify a feature the registry does not contain — and no optimizer rewrite is
claimed: `Optimizer.optimize` is used only to observe that the identity plan with the
baseline objective is what the real pipeline selects, under each search strategy, for
the same rows the page scan covers.

The skip itself *is* implemented in production, at two levels:

1. `SummonDB.Storage.decideSegment` decides `skip` / `acceptAll` / `residual` for a
   page from its `ColZoneMap` (min/max bounds and NULL count); `evalDecision` /
   `scanSegment` execute the decision, `scanSegments` concatenates the surviving
   pages' rows in order, and `scanSegmentsWithMetrics` accounts skipped rows and bytes.
2. `SummonDB.Storage.decideBloomSegment` is that same zone-map decision narrowed by a
   Bloom filter, and `lateMatSegment` uses it to skip a whole columnar batch before
   decoding any column; `lateMatSegmentChecked` falls back when metadata is stale.

Every expected table, metric, and row-id range below is hand-computed. -/

namespace SummonDB.Tests.Coverage.ColPageIndexPrune
open DAG SummonDB.Storage Verification

/-! ## One row group split into four pages -/

private def p0 : Segment := Segment.ofRows [[1], [2], [.null]] [0] 64
private def p1 : Segment := Segment.ofRows [[10], [11], [12]] [0] 64
private def p2 : Segment := Segment.ofRows [] [0] 0
private def p3 : Segment := Segment.ofRows [[.null], [.null]] [0] 64

/-- The row group: pages concatenated, order and duplicates preserved. -/
private def pages : List Segment := [p0, p1, p2, p3]

/-- 8 rows: `1, 2, NULL, 10, 11, 12, NULL, NULL`. -/
private def groupRows : Table :=
  [[1], [2], [.null], [10], [11], [12], [.null], [.null]]

private def gt10 : Pred := .gt (.col 0) (.lit 10)
private def eq11 : Pred := .eq (.col 0) (.lit 11)

/-! ## Expected zone summaries: min/max, NULL count, row count -/

private def expectZones : Bool :=
  p0.zone? 0 == some { bounds := some (.scalar (.num 1), .scalar (.num 2)),
                       hasNull := true, rowCount := 3, nullCount := 1 } &&
  p1.zone? 0 == some { bounds := some (.scalar (.num 10), .scalar (.num 12)),
                       hasNull := false, rowCount := 3, nullCount := 0 } &&
  p2.zone? 0 == some { bounds := none, hasNull := false, rowCount := 0, nullCount := 0 } &&
  p3.zone? 0 == some { bounds := none, hasNull := true, rowCount := 2, nullCount := 2 }

/-! ## Per-page decisions for `col > 10`

`p0` has max 2 < 10 → skip. `p1` brackets 10 → residual: its boundary `min = 10` does
not accept all rows, since `10 > 10` is false. Empty `p2` has no bounds → skip.
All-NULL `p3` → skip. Raising the literal to 12 skips `p1` at its maximum; lowering it
to 9 keeps the residual. -/

private def expectDecisions : Bool :=
  decideSegment p0 gt10 == .skip &&
  decideSegment p1 gt10 == .residual gt10 &&
  decideSegment p2 gt10 == .skip &&
  decideSegment p3 gt10 == .skip &&
  decideSegment p1 (.gt (.col 0) (.lit 12)) == .skip &&
  decideSegment p1 (.gt (.col 0) (.lit 9)) == .acceptAll

/-- Exact residual filtering keeps only the rows past the boundary. -/
private def expectResidual : Bool :=
  evalDecision p1.rows (.residual gt10) == [[11], [12]] &&
  scanSegment gt10 p1 == [[11], [12]] &&
  scanSegment (.gt (.col 0) (.lit 12)) p1 == []

/-! ## Point predicates and NULL counts -/

private def expectEquality : Bool :=
  decideSegment p1 eq11 == .residual eq11 &&
  decideSegment p1 (.eq (.col 0) (.lit 99)) == .skip &&
  decideSegment p1 (.eq (.col 0) (.lit 10)) == .residual (.eq (.col 0) (.lit 10)) &&
  scanSegment eq11 p1 == [[11]] &&
  scanSegments eq11 pages == [[11]] &&
  scanSegments (.eq (.col 0) (.lit 99)) pages == []

/-- `isNull` is decided from the NULL count: `p0` and `p3` are read, `p1` and `p2`
skipped, and the all-NULL non-empty page accepts every row. -/
private def expectNullPrune : Bool :=
  decideSegment p0 (.isNull (.col 0)) == .residual (.isNull (.col 0)) &&
  decideSegment p1 (.isNull (.col 0)) == .skip &&
  decideSegment p2 (.isNull (.col 0)) == .skip &&
  decideSegment p3 (.isNull (.col 0)) == .acceptAll &&
  scanSegments (.isNull (.col 0)) pages == [[.null], [.null], [.null]]

/-! ## Whole-group scan, surviving row-id ranges, and skipped bytes -/

/-- Expected scan results for three predicates, plus duplicate multiplicity. -/
private def expectScan : Bool :=
  scanSegments gt10 pages == [[11], [12]] &&
  scanSegments (.const false) pages == [] &&
  scanSegments (.const true) pages == groupRows &&
  (scanSegments gt10 pages).count [11] == 1

/-- Row-id ranges of the surviving pages, derived from the page sizes: only page 1
survives, covering row ids `3 .. 6` of the 8-row group. -/
private def survivingRanges : List (Nat × Nat) :=
  (pages.zipIdx.filterMap fun (seg, i) =>
    if decideSegment seg gt10 != .skip then
      let start := (pages.take i).foldl (fun acc s => acc + s.rows.length) 0
      some (start, start + seg.rows.length)
    else none)

private def expectRanges : Bool := survivingRanges == [(3, 6)]

/-- Byte accounting: `p0` (64 bytes), `p2` (0) and `p3` (64) are skipped, `p1` (64) is
read; only the two surviving rows are output. -/
private def expectMetrics : Bool :=
  let r := scanSegmentsWithMetrics gt10 pages
  r.1 == [[11], [12]] &&
  r.2.segmentsTotal == 4 && r.2.segmentsSkipped == 3 && r.2.segmentsResidual == 1 &&
  r.2.bytesTotal == 192 && r.2.bytesSkipped == 128 && r.2.rowsOutput == 2

/-! ## Columnar batches: the same skip one level up, before decoding any column -/

/-- `bLow` holds `1, 5, NULL`, whose zone map cannot satisfy `col > 10`; `bHigh`
holds `20, 20`, which satisfies it for every row. -/
private def bLow : ColumnarBatch :=
  ColumnarBatch.ofRows [[1], [5], [.null]] 1 [0] [] 64 64

private def bHigh : ColumnarBatch :=
  ColumnarBatch.ofRows [[20], [20]] 1 [0] [] 64 64

private def batches : List ColumnarBatch := [bLow, bHigh]

/-- `bLow` is skipped outright, so zero columns and zero rows are decoded for it;
`bHigh` accepts every row, so only the requested projection column is decoded for its
2 rows: 1 column read, 2 rows decoded, 0 residual tests, 0 fallbacks. -/
private def expectBatchSkip : Bool :=
  let low := lateMatSegment bLow gt10 [.col 0]
  let high := lateMatSegment bHigh gt10 [.col 0]
  decideBloomSegment bLow.toBloomSegment gt10 == .skip &&
  decideBloomSegment bHigh.toBloomSegment gt10 == .acceptAll &&
  low.1 == [] && low.2.segmentsSkipped == 1 && low.2.rowsDecoded == 0 &&
  low.2.columnsRead == 0 && low.2.residualTests == 0 &&
  high.1 == [[20], [20]] && high.2.segmentsAcceptedAll == 1 &&
  high.2.columnsRead == 1 && high.2.rowsDecoded == 2 &&
  high.2.residualTests == 0 && high.2.fallbacks == 0

/-- Over the list: the skipped batch contributes no rows and no reads, and the output
equals the reference filter+project of the concatenated rows. -/
private def expectBatchList : Bool :=
  let r := lateMatSegments batches gt10 [.col 0]
  r.1 == [[20], [20]] &&
  r.2.segmentsInspected == 2 && r.2.segmentsSkipped == 1 &&
  r.2.segmentsAcceptedAll == 1 && r.2.columnsRead == 1 &&
  r.2.rowsDecoded == 2 && r.2.rowsOutput == 2 && r.2.fallbacks == 0

/-- Adversarial: a batch carrying a stale zone map `[20, 25]` over rows `1, 25` fails
`check`, and the checked path yields the exact reference rows with one fallback. -/
private def staleBatch : ColumnarBatch :=
  { ColumnarBatch.ofRows [[1], [25]] 1 [0] [] 64 64 with
    zones := [(0, { bounds := some (.scalar (.num 20), .scalar (.num 25)),
                    hasNull := false, rowCount := 2, nullCount := 0 })] }

private def expectStaleFallback : Bool :=
  staleBatch.check == false &&
  (lateMatSegmentChecked staleBatch gt10 [.col 0]).1 == [[25]] &&
  (lateMatSegmentChecked staleBatch gt10 [.col 0]).2.fallbacks == 1

/-- The pages and batches satisfy the production validity certificates. -/
private def expectValid : Bool :=
  pages.all (fun s => s.check) == true &&
  batches.all (fun b => b.check) == true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- Independent regression table: every hand-computed expectation, decided. -/
theorem regression :
    expectValid = true ∧ expectZones = true ∧ expectDecisions = true ∧
    expectResidual = true ∧ expectEquality = true ∧ expectNullPrune = true ∧
    expectScan = true ∧ expectRanges = true ∧ expectMetrics = true ∧
    expectBatchSkip = true ∧ expectBatchList = true ∧
    expectStaleFallback = true := by decide

/-! ## Production soundness of the page skip -/

/-- Certified pages carry valid zone summaries, the runtime check agrees with the
semantic invariant, and `ofRows` certifies exact row and NULL counts. -/
theorem zoneContract :
    (∀ (rows : Table) (c : Nat) (zm : ColZoneMap), ColZoneMap.ofRows c rows = some zm →
        zm.Valid c rows) ∧
    (∀ (rows : Table) (cols : List Nat), (Segment.ofRows rows cols).Valid) ∧
    (∀ (seg : Segment), seg.check = true ↔ seg.Valid) ∧
    (∀ (rows : Table) (c : Nat) (zm : ColZoneMap), ColZoneMap.ofRows c rows = some zm →
        zm.rowCount = rows.length ∧
        zm.nullCount = rows.countP (fun r => Row.atCol r c == .null)) :=
  ⟨fun rows c zm h => ColZoneMap.ofRows_valid c rows zm h,
   fun rows cols => Segment.ofRows_valid rows cols,
   fun seg => Segment.check_iff_valid seg,
   fun rows c zm h => ColZoneMap.ofRows_counts c rows zm h⟩

/-- A page whose column summary has no bounds (empty page, or a column with no
non-NULL value) is skipped for any `gt` literal: no read is issued for it. -/
theorem allNullPageContract :
    (∀ (seg : Segment) (c : Nat) (zm : ColZoneMap) (v : Cell),
        seg.zone? c = some zm → zm.bounds = none →
          scanSegment (.gt (.col c) (.lit v)) seg = []) ∧
    (∀ (seg : Segment) (c : Nat) (zm : ColZoneMap) (v : Cell),
        seg.zone? c = some zm → zm.bounds = none →
          scanSegment (.gt (.lit v) (.col c)) seg = []) :=
  ⟨fun seg c zm v hz hb => scanSegment_allNull_gt_col_lit hz hb,
   fun seg c zm v hz hb => scanSegment_allNull_gt_lit_col hz hb⟩

/-- The surviving-page scan equals the ordered reference filter of the concatenated
rows; metrics report the same table, count its rows, and count all input rows. -/
theorem scanContract :
    (∀ (p : Pred) (segs : List Segment), (∀ seg ∈ segs, seg.Valid) →
        scanSegments p segs = (concatSegments segs).filter (SummonDB.test p)) ∧
    (∀ (p : Pred) (segs : List Segment), (∀ seg ∈ segs, seg.Valid) →
        scanSegments p segs =
          (concatSegments segs).filter (fun r => Truth.accept (p.eval r))) ∧
    (∀ (p : Pred) (segs : List Segment), (∀ seg ∈ segs, seg.Valid) →
        (scanSegmentsWithMetrics p segs).1 = scanSegments p segs) ∧
    (∀ (p : Pred) (segs : List Segment),
        (scanSegmentsWithMetrics p segs).2.rowsOutput = (scanSegments p segs).length) ∧
    (∀ (p : Pred) (segs : List Segment),
        (scanSegmentsWithMetrics p segs).2.rowsTotal = (concatSegments segs).length) :=
  ⟨fun p segs hv => scanSegments_eq_filter p segs hv,
   fun p segs hv => scanSegments_eq_filter_eval p segs hv,
   fun p segs _ => scanSegmentsWithMetrics_fst p segs,
   fun p segs => scanSegmentsWithMetrics_rowsOutput p segs,
   fun p segs => scanSegmentsWithMetrics_rowsTotal p segs⟩

/-- Page-level decisions: the min/max range test is sound for `gt`, and
`evalDecision_eq_filter` turns any certified decision into the exact filtered rows —
which is why `.skip` and `.acceptAll` may avoid decoding a page's payload. -/
theorem pageDecisionContract :
    (∀ (seg : Segment) (h : seg.Valid) (a b : Expr),
        (decideGt seg a b).Sound seg.rows (.gt a b)) ∧
    (∀ (rows : Table) (p : Pred) (d : SegmentDecision), d.Sound rows p →
        evalDecision rows d = rows.filter (SummonDB.test p)) ∧
    (∀ (p : Pred) (seg : Segment), seg.Valid →
        scanSegment p seg = seg.rows.filter (SummonDB.test p)) ∧
    (∀ (p : Pred) (seg : Segment),
        scanSegmentChecked p seg = seg.rows.filter (SummonDB.test p)) :=
  ⟨fun seg h a b => decideGt_sound seg h a b,
   fun rows p d hd => evalDecision_eq_filter hd,
   fun p seg hv => scanSegment_eq_filter p seg hv,
   fun p seg => scanSegmentChecked_eq_filter p seg⟩

/-- Rows and byte accounting are internally consistent on every page set: the reported
rows partition the input rows, and skipped bytes never exceed the total. -/
theorem metricsContract :
    (∀ (p : Pred) (segs : List Segment),
        let m := (scanSegmentsWithMetrics p segs).2
        m.rowsTotal = m.rowsSkipped + m.rowsAcceptedAll + m.rowsResidualEvaluated) ∧
    (∀ (p : Pred) (segs : List Segment),
        (scanSegmentsWithMetrics p segs).2.bytesSkipped ≤
          (scanSegmentsWithMetrics p segs).2.bytesTotal) :=
  ⟨fun p segs => scanSegmentsWithMetrics_rows_partition p segs,
   fun p segs => scanSegmentsWithMetrics_bytes_le p segs⟩

/-- `scanSegments` over pages built from row tables equals the exact filter of the
flattened tables, for any predicate and any page split. -/
theorem ofRowsContract :
    ∀ (p : Pred) (tables : List Table) (cols : List Nat),
      scanSegments p (tables.map (fun t => Segment.ofRows t cols)) =
        (tables.flatMap id).filter (SummonDB.test p) :=
  fun p tables cols => scanSegments_ofRows p tables cols

/-- The columnar batch contract: for valid batches the zone-map/Bloom skip plus late
materialization reproduces the ordered reference filter+project, and the checked path
is unconditional — stale metadata falls back instead of losing rows. -/
theorem batchContract :
    (∀ (b : ColumnarBatch), b.Valid → ∀ (p : Pred) (es : List Expr),
        (lateMatSegment b p es).1 =
          (b.toRows.filter (SummonDB.test p)).map (project es)) ∧
    (∀ (b : ColumnarBatch) (p : Pred) (es : List Expr),
        (lateMatSegmentChecked b p es).1 =
          (b.toRows.filter (SummonDB.test p)).map (project es)) ∧
    (∀ (bs : List ColumnarBatch), (∀ b ∈ bs, b.Valid) → ∀ (p : Pred) (es : List Expr),
        (lateMatSegments bs p es).1 =
          ((concatBatches bs).filter (SummonDB.test p)).map (project es)) :=
  ⟨fun b hv p es => lateMatSegment_eq_ref b hv p es,
   fun b p es => lateMatSegmentChecked_eq_ref b p es,
   fun bs hv p es => lateMatSegments_eq_ref bs hv p es⟩

/-! ## The optimizer over the same rows -/

/-- The topic id checked against the production registry below. -/
private def topicId : String := "col.page-index-prune"

/-- Filtering the production registry by the topic id leaves no rule, so this topic
has no registered rewrite to fire. -/
private def topicRules := standardRegistry.rules.filter (·.id == topicId)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem topicAbsent : topicRules = [] := List.isEmpty_iff.mp (by decide : topicRules.isEmpty = true)

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create topicRules).get (by rw [topicAbsent]; decide) }

/-- The same 8 rows as a logical plan of two roots: a scan, plus a filter over that
scan, so a rewrite (none exists) would have something to change. -/
private def planRoots : MultiRoot :=
  ⟨[.filter gt10 0, .scan "events"], [0, 1]⟩

private def db : DB := fun _ => groupRows

private def sources : Schemas := fun _ => some [.number]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := planRoots, sources, strategy, physicalDepth := some 0,
    disabled := if enabled then [] else [topicId] }

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem guarded :
    planRoots.validate sources = some [[.number], [.number]] ∧
    planRoots.eval db = [[[11], [12]], groupRows] := by decide

/-- With no prune rule available, the selected plan is the input plan and its price is
the baseline objective, while shared execution yields the exact filter view and
unfiltered scan view. `enabled` and `disabled` requests both take this path, which
records that the topic is unimplemented as a rewrite. -/
private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  return r.plan == planRoots &&
    r.cost == opt.objective planRoots &&
    r.execute db {} == [[[11], [12]], groupRows] &&
    r.plan.validate sources == some [[.number], [.number]]

/-- Independently of the optimizer, the page scan over the same data returns the
filter view's rows, so the two paths agree on concrete data. -/
private def checkPages : Bool :=
  scanSegments gt10 pages == [[11], [12]] &&
  (planRoots.eval db).headD [] == [[11], [12]]

#guard expectValid
#guard expectZones
#guard expectDecisions
#guard expectResidual
#guard expectEquality
#guard expectNullPrune
#guard expectScan
#guard expectRanges
#guard expectMetrics
#guard expectBatchSkip
#guard expectBatchList
#guard expectStaleFallback
#guard topicRules.isEmpty
#guard checkPages
#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

end SummonDB.Tests.Coverage.ColPageIndexPrune
