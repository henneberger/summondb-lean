import SummonDB.Storage.Pruning.Scan

namespace SummonDB.Storage

/-! ## Pruning telemetry and operation counters -/

/-- Measured execution counters for segment pruning over a table. -/
structure PruningMetrics where
  segmentsTotal : Nat := 0
  segmentsSkipped : Nat := 0
  segmentsAcceptedAll : Nat := 0
  segmentsResidual : Nat := 0
  rowsTotal : Nat := 0
  rowsSkipped : Nat := 0
  rowsAcceptedAll : Nat := 0
  rowsResidualEvaluated : Nat := 0
  rowsOutput : Nat := 0
  bytesTotal : Nat := 0
  bytesSkipped : Nat := 0
  deriving Repr, DecidableEq, Hashable

def PruningMetrics.add (a b : PruningMetrics) : PruningMetrics :=
  { segmentsTotal := a.segmentsTotal + b.segmentsTotal
    segmentsSkipped := a.segmentsSkipped + b.segmentsSkipped
    segmentsAcceptedAll := a.segmentsAcceptedAll + b.segmentsAcceptedAll
    segmentsResidual := a.segmentsResidual + b.segmentsResidual
    rowsTotal := a.rowsTotal + b.rowsTotal
    rowsSkipped := a.rowsSkipped + b.rowsSkipped
    rowsAcceptedAll := a.rowsAcceptedAll + b.rowsAcceptedAll
    rowsResidualEvaluated := a.rowsResidualEvaluated + b.rowsResidualEvaluated
    rowsOutput := a.rowsOutput + b.rowsOutput
    bytesTotal := a.bytesTotal + b.bytesTotal
    bytesSkipped := a.bytesSkipped + b.bytesSkipped }

/-- Execute certified pruning on one segment while recording rows/bytes skipped
and residual rows evaluated. -/
def scanSegmentWithMetrics (p : Pred) (seg : Segment) : Table × PruningMetrics :=
  let d := decideSegment seg p
  let out := evalDecision seg.rows d
  let n := seg.rows.length
  let metrics : PruningMetrics := match d with
    | .skip =>
      { segmentsTotal := 1, segmentsSkipped := 1,
        rowsTotal := n, rowsSkipped := n, rowsOutput := 0,
        bytesTotal := seg.byteSize, bytesSkipped := seg.byteSize }
    | .acceptAll =>
      { segmentsTotal := 1, segmentsAcceptedAll := 1,
        rowsTotal := n, rowsAcceptedAll := n, rowsOutput := n,
        bytesTotal := seg.byteSize, bytesSkipped := 0 }
    | .residual _ =>
      { segmentsTotal := 1, segmentsResidual := 1,
        rowsTotal := n, rowsResidualEvaluated := n, rowsOutput := out.length,
        bytesTotal := seg.byteSize, bytesSkipped := 0 }
  (out, metrics)

/-- Execute certified pruning over concatenated segments and aggregate metrics. -/
def scanSegmentsWithMetrics (p : Pred) (segs : List Segment) : Table × PruningMetrics :=
  segs.foldr
    (fun seg acc =>
      let (out, m) := scanSegmentWithMetrics p seg
      (out ++ acc.1, m.add acc.2))
    ([], {})

theorem scanSegmentWithMetrics_fst (p : Pred) (seg : Segment) :
    (scanSegmentWithMetrics p seg).1 = scanSegment p seg := rfl

theorem scanSegmentsWithMetrics_fst (p : Pred) (segs : List Segment) :
    (scanSegmentsWithMetrics p segs).1 = scanSegments p segs := by
  induction segs with
  | nil => rfl
  | cons seg rest ih =>
    unfold scanSegmentsWithMetrics scanSegments at ih ⊢
    simp only [List.foldr_cons, List.flatMap_cons]
    rw [scanSegmentWithMetrics_fst, ih]

theorem scanSegmentsWithMetrics_eq_filter (p : Pred) (segs : List Segment)
    (hvalid : ∀ seg ∈ segs, seg.Valid) :
    (scanSegmentsWithMetrics p segs).1 = (concatSegments segs).filter (test p) := by
  rw [scanSegmentsWithMetrics_fst, scanSegments_eq_filter p segs hvalid]

theorem scanSegmentWithMetrics_rows_partition (p : Pred) (seg : Segment) :
    let m := (scanSegmentWithMetrics p seg).2
    m.rowsTotal = m.rowsSkipped + m.rowsAcceptedAll + m.rowsResidualEvaluated := by
  unfold scanSegmentWithMetrics
  cases decideSegment seg p <;> simp

theorem scanSegmentWithMetrics_bytes_le (p : Pred) (seg : Segment) :
    (scanSegmentWithMetrics p seg).2.bytesSkipped ≤ (scanSegmentWithMetrics p seg).2.bytesTotal := by
  unfold scanSegmentWithMetrics
  cases decideSegment seg p <;> simp

private theorem scanSegmentsWithMetrics_cons (p : Pred) (seg : Segment) (rest : List Segment) :
    scanSegmentsWithMetrics p (seg :: rest) =
      ((scanSegmentWithMetrics p seg).1 ++ (scanSegmentsWithMetrics p rest).1,
       (scanSegmentWithMetrics p seg).2.add (scanSegmentsWithMetrics p rest).2) := rfl

theorem scanSegmentsWithMetrics_rows_partition (p : Pred) (segs : List Segment) :
    let m := (scanSegmentsWithMetrics p segs).2
    m.rowsTotal = m.rowsSkipped + m.rowsAcceptedAll + m.rowsResidualEvaluated := by
  induction segs with
  | nil => rfl
  | cons seg rest ih =>
    rw [scanSegmentsWithMetrics_cons]
    simp only [PruningMetrics.add]
    have hseg := scanSegmentWithMetrics_rows_partition p seg
    dsimp only at ih hseg ⊢
    omega

theorem scanSegmentsWithMetrics_bytes_le (p : Pred) (segs : List Segment) :
    (scanSegmentsWithMetrics p segs).2.bytesSkipped ≤
      (scanSegmentsWithMetrics p segs).2.bytesTotal := by
  induction segs with
  | nil => exact Nat.le_refl 0
  | cons seg rest ih =>
    rw [scanSegmentsWithMetrics_cons]
    simp only [PruningMetrics.add]
    have hseg := scanSegmentWithMetrics_bytes_le p seg
    omega

theorem scanSegmentsWithMetrics_rowsTotal (p : Pred) (segs : List Segment) :
    (scanSegmentsWithMetrics p segs).2.rowsTotal = (concatSegments segs).length := by
  induction segs with
  | nil => rfl
  | cons seg rest ih =>
    rw [scanSegmentsWithMetrics_cons]
    simp only [PruningMetrics.add, concatSegments, List.flatMap_cons, List.length_append] at ih ⊢
    have hseg : (scanSegmentWithMetrics p seg).2.rowsTotal = seg.rows.length := by
      unfold scanSegmentWithMetrics; cases decideSegment seg p <;> rfl
    omega

theorem scanSegmentsWithMetrics_rowsOutput (p : Pred) (segs : List Segment) :
    (scanSegmentsWithMetrics p segs).2.rowsOutput = (scanSegments p segs).length := by
  induction segs with
  | nil => rfl
  | cons seg rest ih =>
    rw [scanSegmentsWithMetrics_cons]
    simp only [PruningMetrics.add, scanSegments, List.flatMap_cons, List.length_append] at ih ⊢
    have hseg : (scanSegmentWithMetrics p seg).2.rowsOutput = (scanSegment p seg).length := by
      unfold scanSegmentWithMetrics scanSegment
      cases decideSegment seg p <;> simp [evalDecision]
    omega

end SummonDB.Storage
