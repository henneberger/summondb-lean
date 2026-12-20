import SummonDB.Storage.Columnar.Batch

namespace SummonDB.Storage

/-!
## Projection-Aware Late Materialization with Telemetry and Checked Fallback

Covers `col.late-decode`, `col.global-late-mat`, `col.page-index-prune`,
`col.shard-segment-prune`, `col.bloom-skip`, and `col.synthetic-source`:
- Column dependency extraction (`Expr.cols`, `Pred.cols`, `projectCols`).
- Two-stage late materialization per columnar batch:
  1. Prune via zone maps + Bloom filters (`decideBatch`).
  2. For `.residual q`, decode ONLY `q.cols` to collect surviving stable row IDs,
     then late-materialize `es` ONLY at surviving row IDs.
  3. For `.acceptAll`, skip filter evaluation and decode ONLY `projectCols es`.
  4. For `.skip`, decode 0 columns and 0 rows.
- Checked variant (`lateMatSegmentChecked`) rejects stale metadata or unaligned
  batches and falls back to exact reference scanning.
- Measured telemetry (`LateMatMetrics`): segments inspected/skipped/accepted/residual,
  columns read, rows decoded, residual tests, rows output, and fallbacks.
-/

/-- Extract distinct column indices referenced by an `Expr`. -/
def exprCols : Expr → List Nat
  | .abs x => exprCols x
  | .lit _ => []
  | .col i => [i]
  | .add a b => (exprCols a ++ exprCols b).eraseDups
  | .call builtin a b => (exprCols a ++ exprCols b).eraseDups
  | .mul a b => (exprCols a ++ exprCols b).eraseDups

/-- Extract distinct column indices referenced by a `Pred`. -/
def predCols : Pred → List Nat
  | .const _ | .unknown => []
  | .isNull a => exprCols a
  | .notDistinct a b => (exprCols a ++ exprCols b).eraseDups
  | .gt a b => (exprCols a ++ exprCols b).eraseDups
  | .eq a b => (exprCols a ++ exprCols b).eraseDups
  | .and a b => (predCols a ++ predCols b).eraseDups
  | .or a b => (predCols a ++ predCols b).eraseDups
  | .neg p => predCols p

/-- Extract distinct column indices referenced by a projection list. -/
def projectCols (es : List Expr) : List Nat :=
  (es.flatMap exprCols).eraseDups

/-- Measured execution counters for columnar late materialization. -/
structure LateMatMetrics where
  segmentsInspected : Nat := 0
  segmentsSkipped : Nat := 0
  segmentsAcceptedAll : Nat := 0
  segmentsResidual : Nat := 0
  columnsRead : Nat := 0
  rowsDecoded : Nat := 0
  residualTests : Nat := 0
  rowsOutput : Nat := 0
  fallbacks : Nat := 0
  deriving Repr, DecidableEq, Hashable

def LateMatMetrics.add (a b : LateMatMetrics) : LateMatMetrics :=
  { segmentsInspected := a.segmentsInspected + b.segmentsInspected
    segmentsSkipped := a.segmentsSkipped + b.segmentsSkipped
    segmentsAcceptedAll := a.segmentsAcceptedAll + b.segmentsAcceptedAll
    segmentsResidual := a.segmentsResidual + b.segmentsResidual
    columnsRead := a.columnsRead + b.columnsRead
    rowsDecoded := a.rowsDecoded + b.rowsDecoded
    residualTests := a.residualTests + b.residualTests
    rowsOutput := a.rowsOutput + b.rowsOutput
    fallbacks := a.fallbacks + b.fallbacks }

/-- Late-materialized filter+project over one certified `ColumnarBatch`,
recording exact segments inspected, columns read, rows decoded, and residual tests. -/
def lateMatSegment (b : ColumnarBatch) (p : Pred) (es : List Expr) :
    Table × LateMatMetrics :=
  let d := decideBloomSegment b.toBloomSegment p
  let pCols := projectCols es
  match d with
  | .skip =>
    ([], { segmentsInspected := 1, segmentsSkipped := 1 })
  | .acceptAll =>
    let rowIds := List.range b.rowCount
    let out := b.gatherRowIds rowIds es
    (out,
      { segmentsInspected := 1
        segmentsAcceptedAll := 1
        columnsRead := pCols.length
        rowsDecoded := if pCols.isEmpty then 0 else b.rowCount
        residualTests := 0
        rowsOutput := out.length })
  | .residual q =>
    let qCols := predCols q
    let survivingIds := (List.range b.rowCount).filter fun id => b.testAt id q
    let out := b.gatherRowIds survivingIds es
    let extraProjCols := pCols.filter fun c => !qCols.contains c
    let colsTouched :=
      if survivingIds.isEmpty then qCols.length
      else (qCols ++ pCols).eraseDups.length
    let decodedCells :=
      (if qCols.isEmpty then 0 else b.rowCount) +
      (if extraProjCols.isEmpty then 0 else survivingIds.length)
    (out,
      { segmentsInspected := 1
        segmentsResidual := 1
        columnsRead := colsTouched
        rowsDecoded := decodedCells
        residualTests := b.rowCount
        rowsOutput := out.length })

/-- Runtime-checked late-materialized filter+project: verifies batch alignment,
NULL masks, zone maps, and Bloom filters before pruning or late materialization.
Falls back to exact reference scanning when metadata is stale or batches are unaligned. -/
def lateMatSegmentChecked (b : ColumnarBatch) (p : Pred) (es : List Expr) :
    Table × LateMatMetrics :=
  if b.check then
    lateMatSegment b p es
  else
    let refRows := b.toRows
    let out := (refRows.filter (test p)).map (project es)
    (out,
      { segmentsInspected := 1
        segmentsResidual := 1
        columnsRead := b.width
        rowsDecoded := b.rowCount
        residualTests := b.rowCount
        rowsOutput := out.length
        fallbacks := 1 })

/-- Late-materialized filter+project across concatenated certified batches. -/
def lateMatSegments (bs : List ColumnarBatch) (p : Pred) (es : List Expr) :
    Table × LateMatMetrics :=
  bs.foldr
    (fun b acc =>
      let (out, m) := lateMatSegment b p es
      (out ++ acc.1, m.add acc.2))
    ([], {})

/-- Runtime-checked late-materialized filter+project across concatenated batches
(handles mixed safe, uncertain, stale, and unaligned batches). -/
def lateMatSegmentsChecked (bs : List ColumnarBatch) (p : Pred) (es : List Expr) :
    Table × LateMatMetrics :=
  bs.foldr
    (fun b acc =>
      let (out, m) := lateMatSegmentChecked b p es
      (out ++ acc.1, m.add acc.2))
    ([], {})

/-- Fundamental late-materialization theorem: for a valid `ColumnarBatch`,
two-stage late materialization produces the exact same ordered output rows as
ordered reference scanning `(b.toRows.filter (test p)).map (project es)`. -/
theorem lateMatSegment_eq_ref (b : ColumnarBatch) (hvalid : b.Valid)
    (p : Pred) (es : List Expr) :
    (lateMatSegment b p es).1 = (b.toRows.filter (test p)).map (project es) := by
  have hsound := decideBloomSegment_sound b.toBloomSegment hvalid.2.2 p
  have hhw : b.columns.length = b.width := hvalid.1
  unfold lateMatSegment
  cases hd : decideBloomSegment b.toBloomSegment p with
  | skip =>
    rw [hd] at hsound
    simp only
    have hnil : b.toRows.filter (test p) = [] := by
      rw [List.filter_eq_nil_iff]
      intro r hr
      simp [hsound r hr]
    rw [hnil]; rfl
  | acceptAll =>
    rw [hd] at hsound
    simp only
    rw [ColumnarBatch.gatherRowIds_eq_map hhw]
    have hall : b.toRows.filter (test p) = b.toRows := List.filter_eq_self.2 hsound
    rw [hall]; rfl
  | residual q =>
    rw [hd] at hsound
    simp only
    rw [ColumnarBatch.gatherRowIds_eq_map hhw]
    congr 1
    unfold ColumnarBatch.toRows
    rw [List.filter_map]
    congr 1
    apply List.filter_congr
    intro id hid
    simp only [Function.comp_apply]
    rw [ColumnarBatch.testAt_eq_test_reconstructRow hhw id q]
    exact hsound (b.reconstructRow id) (List.mem_map.2 ⟨id, hid, rfl⟩)

/-- Unconditional soundness of runtime-checked late materialization: stale metadata
or unaligned batches trigger verified fallback and still match ordered reference scanning. -/
theorem lateMatSegmentChecked_eq_ref (b : ColumnarBatch) (p : Pred) (es : List Expr) :
    (lateMatSegmentChecked b p es).1 = (b.toRows.filter (test p)).map (project es) := by
  unfold lateMatSegmentChecked
  split
  · rename_i hcheck
    exact lateMatSegment_eq_ref b ((ColumnarBatch.check_iff_valid b).1 hcheck) p es
  · rfl

theorem lateMatSegments_eq_ref (bs : List ColumnarBatch)
    (hvalid : ∀ b ∈ bs, b.Valid) (p : Pred) (es : List Expr) :
    (lateMatSegments bs p es).1 = ((concatBatches bs).filter (test p)).map (project es) := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    unfold lateMatSegments at ih ⊢
    simp only [List.foldr_cons, concatBatches, List.flatMap_cons, List.filter_append,
      List.map_append] at ih ⊢
    rw [lateMatSegment_eq_ref b (hvalid b (List.mem_cons_self ..)) p es,
      ih (fun x hx => hvalid x (List.mem_cons_of_mem _ hx))]

theorem lateMatSegmentsChecked_eq_ref (bs : List ColumnarBatch) (p : Pred) (es : List Expr) :
    (lateMatSegmentsChecked bs p es).1 = ((concatBatches bs).filter (test p)).map (project es) := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    unfold lateMatSegmentsChecked at ih ⊢
    simp only [List.foldr_cons, concatBatches, List.flatMap_cons, List.filter_append,
      List.map_append] at ih ⊢
    rw [lateMatSegmentChecked_eq_ref b p es, ih]

end SummonDB.Storage
