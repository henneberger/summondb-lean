import SummonDB.Storage.Summaries.Bloom

namespace SummonDB.Storage

/-!
## Projection-Aware Columnar Batches with Aligned NULL Masks

Covers `col.late-decode`, `col.global-late-mat`, `col.synthetic-source`, and
`col.projection-chain`:
- `ColumnChunk` with explicit `values : List Cell` and aligned `nullMask : List Bool`.
- `ColumnChunk.Aligned` / `checkAligned` ensuring batch lengths and NULL masks match.
- `ColumnarBatch` with per-column chunks, zone maps, and Bloom filters.
- Projection-aware expression and predicate evaluation (`evalExprAt`, `testAt`,
  `projectAt`, `gatherRowIds`) that read only referenced columns at stable row IDs
  (including repeated row IDs), proved identical to ordered row reconstruction.
-/

/-- A single column chunk inside a columnar batch, pairing encoded cell values
with an explicit row-aligned NULL validity bitmap (`true` = NULL). -/
structure ColumnChunk where
  values : List Cell
  nullMask : List Bool
  encodedBytes : Nat := 0
  deriving Repr, DecidableEq, Hashable

/-- Alignment invariant for a `ColumnChunk` of logical length `n`:
- `values` has length `n`;
- `nullMask` is aligned position-for-position with `values.map (· == .null)`. -/
def ColumnChunk.Aligned (n : Nat) (ch : ColumnChunk) : Prop :=
  ch.values.length = n ∧ ch.nullMask = ch.values.map (· == .null)

/-- Computable certificate check for `ColumnChunk.Aligned`. -/
def ColumnChunk.checkAligned (n : Nat) (ch : ColumnChunk) : Bool :=
  ch.values.length == n && ch.nullMask == ch.values.map (· == .null)

theorem ColumnChunk.checkAligned_iff (n : Nat) (ch : ColumnChunk) :
    ch.checkAligned n = true ↔ ch.Aligned n := by
  simp [checkAligned, Aligned]

/-- Construct an aligned `ColumnChunk` from a list of cells. -/
def ColumnChunk.ofCells (cells : List Cell) (encodedBytes : Nat := 0) : ColumnChunk :=
  { values := cells
    nullMask := cells.map (· == .null)
    encodedBytes := encodedBytes }

theorem ColumnChunk.ofCells_aligned (cells : List Cell) (encodedBytes : Nat := 0) :
    (ColumnChunk.ofCells cells encodedBytes).Aligned cells.length :=
  ⟨rfl, rfl⟩

/-- Read a cell from `ch` at row position `rowId`, consulting `nullMask` first. -/
def ColumnChunk.readAt (ch : ColumnChunk) (rowId : Nat) : Cell :=
  if ch.nullMask[rowId]?.getD true then
    .null
  else
    ch.values[rowId]?.getD .null

/-- Under `Aligned n`, `readAt` returns the exact underlying cell value (or `.null`
when out of range). -/
theorem ColumnChunk.readAt_eq_getD {n : Nat} {ch : ColumnChunk} (h : ch.Aligned n)
    (rowId : Nat) :
    ch.readAt rowId = ch.values[rowId]?.getD .null := by
  unfold readAt
  rw [h.2]
  by_cases hi : rowId < ch.values.length
  · have hi' : rowId < (ch.values.map (· == .null)).length := by simpa using hi
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi', List.getElem_map]
    simp only [Option.getD_some]
    by_cases hnull : ch.values[rowId] = .null
    · simp [hnull]
    · simp [hnull]
  · have hge : ch.values.length ≤ rowId := Nat.le_of_not_lt hi
    have hge' : (ch.values.map (· == .null)).length ≤ rowId := by simpa using hge
    rw [List.getElem?_eq_none hge, List.getElem?_eq_none hge']
    rfl

/-- A columnar storage batch with `width` columns, `rowCount` rows, and optional
per-column zone maps and Bloom filters. -/
structure ColumnarBatch where
  rowCount : Nat
  width : Nat
  columns : List ColumnChunk
  zones : List (Nat × ColZoneMap) := []
  blooms : List (Nat × BloomFilter) := []
  byteSize : Nat := 0
  deriving Repr, DecidableEq, Hashable

/-- Read column `col` at row position `rowId` without touching other columns. -/
def ColumnarBatch.cellAt (b : ColumnarBatch) (col rowId : Nat) : Cell :=
  match b.columns[col]? with
  | none => .null
  | some ch => ch.readAt rowId

/-- Reconstruct a full logical row at `rowId` across `0 .. b.width - 1`. -/
def ColumnarBatch.reconstructRow (b : ColumnarBatch) (rowId : Nat) : Row :=
  (List.range b.width).map fun c => b.cellAt c rowId

/-- Reconstruct the full ordered `Table` for batch `b`. -/
def ColumnarBatch.toRows (b : ColumnarBatch) : Table :=
  (List.range b.rowCount).map b.reconstructRow

/-- View `b` as a `BloomSegment` for metadata pruning. -/
def ColumnarBatch.toBloomSegment (b : ColumnarBatch) : BloomSegment :=
  { seg := { rows := b.toRows, zones := b.zones, byteSize := b.byteSize }
    blooms := b.blooms }

/-- Structural and metadata validity of a `ColumnarBatch`:
- exactly `b.width` column chunks;
- every column chunk is aligned to `b.rowCount` (lengths + NULL masks);
- all zone maps and Bloom filters are valid for `b.toRows`. -/
def ColumnarBatch.Valid (b : ColumnarBatch) : Prop :=
  b.columns.length = b.width ∧
  (∀ ch ∈ b.columns, ch.Aligned b.rowCount) ∧
  b.toBloomSegment.Valid

/-- Computable certificate check verifying batch alignment, NULL masks, zone maps,
and Bloom filters. Rejects unaligned batches and stale metadata. -/
def ColumnarBatch.check (b : ColumnarBatch) : Bool :=
  b.columns.length == b.width &&
  b.columns.all (·.checkAligned b.rowCount) &&
  b.toBloomSegment.check

theorem ColumnarBatch.check_iff_valid (b : ColumnarBatch) :
    b.check = true ↔ b.Valid := by
  simp only [check, Valid, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    ColumnChunk.checkAligned_iff, BloomSegment.check_iff_valid, and_assoc]

/-- Direct projection-aware expression evaluation at `rowId`: reads only columns
referenced by `e`. -/
def ColumnarBatch.evalExprAt (b : ColumnarBatch) (rowId : Nat) : Expr → Cell
  | .abs x => (b.evalExprAt rowId x).absolute
  | .lit v => v
  | .col i => b.cellAt i rowId
  | .add a c => Cell.arith (· + ·) (b.evalExprAt rowId a) (b.evalExprAt rowId c)
  | .call op a c => op.eval (b.evalExprAt rowId a) (b.evalExprAt rowId c)
  | .mul a c => Cell.arith (· * ·) (b.evalExprAt rowId a) (b.evalExprAt rowId c)

/-- Direct projection-aware predicate evaluation at `rowId`: reads only columns
referenced by `p`. -/
def ColumnarBatch.evalPredAt (b : ColumnarBatch) (rowId : Nat) : Pred → Truth
  | .const v => some v
  | .unknown => none
  | .isNull a => some (decide (b.evalExprAt rowId a = .null))
  | .notDistinct a c => some (decide (b.evalExprAt rowId a = b.evalExprAt rowId c))
  | .gt a c => (b.evalExprAt rowId a).sqlGt (b.evalExprAt rowId c)
  | .eq a c => (b.evalExprAt rowId a).sqlEq (b.evalExprAt rowId c)
  | .and a c => Truth.and (b.evalPredAt rowId a) (b.evalPredAt rowId c)
  | .or a c => Truth.or (b.evalPredAt rowId a) (b.evalPredAt rowId c)
  | .neg p => Truth.neg (b.evalPredAt rowId p)

def ColumnarBatch.testAt (b : ColumnarBatch) (rowId : Nat) (p : Pred) : Bool :=
  Truth.accept (b.evalPredAt rowId p)

def ColumnarBatch.projectAt (b : ColumnarBatch) (rowId : Nat) (es : List Expr) : Row :=
  es.map (b.evalExprAt rowId)

/-- Gather projected rows at arbitrary `rowIds` (supporting stable positions,
reordered positions, and repeated row IDs). -/
def ColumnarBatch.gatherRowIds (b : ColumnarBatch) (rowIds : List Nat) (es : List Expr) : Table :=
  rowIds.map fun id => b.projectAt id es

theorem ColumnarBatch.atCol_reconstructRow {b : ColumnarBatch}
    (hw : b.columns.length = b.width) (rowId c : Nat) :
    Row.atCol (b.reconstructRow rowId) c = b.cellAt c rowId := by
  unfold Row.atCol reconstructRow
  by_cases hc : c < b.width
  · have hc' : c < ((List.range b.width).map fun i => b.cellAt i rowId).length := by
      simpa using hc
    rw [List.getElem?_eq_getElem hc', List.getElem_map, List.getElem_range]
    rfl
  · have hge : ((List.range b.width).map fun i => b.cellAt i rowId).length ≤ c := by
      simpa using Nat.le_of_not_lt hc
    rw [List.getElem?_eq_none hge]
    unfold cellAt
    have hge' : b.columns.length ≤ c := by rw [hw]; exact Nat.le_of_not_lt hc
    rw [List.getElem?_eq_none hge']
    rfl

theorem ColumnarBatch.evalExprAt_eq_eval_reconstructRow {b : ColumnarBatch}
    (hw : b.columns.length = b.width) (rowId : Nat) (e : Expr) :
    b.evalExprAt rowId e = e.eval (b.reconstructRow rowId) := by
  induction e with
  | lit _ => rfl
  | col i =>
    simp only [evalExprAt, Expr.eval]
    exact (atCol_reconstructRow hw rowId i).symm
  | abs x ih => simp only [evalExprAt, Expr.eval, ih]
  | add a c iha ihc => simp only [evalExprAt, Expr.eval, iha, ihc]
  | call op a c iha ihc => simp only [evalExprAt, Expr.eval, iha, ihc]
  | mul a c iha ihc => simp only [evalExprAt, Expr.eval, iha, ihc]

theorem ColumnarBatch.evalPredAt_eq_eval_reconstructRow {b : ColumnarBatch}
    (hw : b.columns.length = b.width) (rowId : Nat) (p : Pred) :
    b.evalPredAt rowId p = p.eval (b.reconstructRow rowId) := by
  induction p with
  | const _ | unknown => rfl
  | isNull a => simp only [evalPredAt, Pred.eval, evalExprAt_eq_eval_reconstructRow hw]
  | notDistinct a c => simp only [evalPredAt, Pred.eval, evalExprAt_eq_eval_reconstructRow hw]
  | gt a c => simp only [evalPredAt, Pred.eval, evalExprAt_eq_eval_reconstructRow hw]
  | eq a c => simp only [evalPredAt, Pred.eval, evalExprAt_eq_eval_reconstructRow hw]
  | and a c iha ihc => simp only [evalPredAt, Pred.eval, iha, ihc]
  | or a c iha ihc => simp only [evalPredAt, Pred.eval, iha, ihc]
  | neg p ih => simp only [evalPredAt, Pred.eval, ih]

theorem ColumnarBatch.testAt_eq_test_reconstructRow {b : ColumnarBatch}
    (hw : b.columns.length = b.width) (rowId : Nat) (p : Pred) :
    b.testAt rowId p = test p (b.reconstructRow rowId) := by
  unfold testAt test
  rw [evalPredAt_eq_eval_reconstructRow hw]

theorem ColumnarBatch.projectAt_eq_project_reconstructRow {b : ColumnarBatch}
    (hw : b.columns.length = b.width) (rowId : Nat) (es : List Expr) :
    b.projectAt rowId es = project es (b.reconstructRow rowId) := by
  unfold projectAt project
  exact List.map_congr_left fun e _ => evalExprAt_eq_eval_reconstructRow hw rowId e

/-- Exact reconstruction theorem for arbitrary (including repeated) row IDs. -/
theorem ColumnarBatch.gatherRowIds_eq_map {b : ColumnarBatch}
    (hw : b.columns.length = b.width) (rowIds : List Nat) (es : List Expr) :
    b.gatherRowIds rowIds es = (rowIds.map b.reconstructRow).map (project es) := by
  unfold gatherRowIds
  rw [List.map_map]
  exact List.map_congr_left fun id _ => projectAt_eq_project_reconstructRow hw id es

/-- Construct a certified `ColumnarBatch` from a row-oriented `Table` of width `width`,
building aligned column chunks, zone maps, and Bloom filters. -/
def ColumnarBatch.ofRows (rows : Table) (width : Nat) (zoneCols : List Nat := [])
    (bloomCols : List Nat := []) (byteSize : Nat := 0) (bloomBits : Nat := 64) : ColumnarBatch :=
  let cols := (List.range width).map fun c =>
    ColumnChunk.ofCells (rows.map fun r => Row.atCol r c)
  let base : ColumnarBatch :=
    { rowCount := rows.length, width := width, columns := cols, byteSize := byteSize }
  let reconstructed := base.toRows
  { base with
    zones := zoneCols.filterMap fun c => (ColZoneMap.ofRows c reconstructed).map (fun zm => (c, zm))
    blooms := bloomCols.map fun c => (c, BloomFilter.ofRows c reconstructed bloomBits) }

theorem ColumnarBatch.ofRows_valid (rows : Table) (width : Nat) (zoneCols : List Nat := [])
    (bloomCols : List Nat := []) (byteSize : Nat := 0) (bloomBits : Nat := 64) :
    (ColumnarBatch.ofRows rows width zoneCols bloomCols byteSize bloomBits).Valid := by
  unfold ofRows Valid toBloomSegment BloomSegment.Valid
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro ch hch
    simp only [List.mem_map, List.mem_range] at hch
    rcases hch with ⟨c, _, rfl⟩
    simp [ColumnChunk.Aligned, ColumnChunk.ofCells]
  · intro entry hmem
    simp only [List.mem_filterMap] at hmem
    rcases hmem with ⟨c, _, hmap⟩
    rcases Option.map_eq_some_iff.1 hmap with ⟨zm, hzm, rfl⟩
    exact ColZoneMap.ofRows_valid c _ zm hzm
  · intro entry hmem
    simp only [List.mem_map] at hmem
    rcases hmem with ⟨c, _, rfl⟩
    exact BloomFilter.ofRows_valid c _ bloomBits

/-- Exact round-trip: for rectangular tables where every row has length `width`,
`(ColumnarBatch.ofRows rows width ...).toRows = rows`. -/
theorem ColumnarBatch.toRows_ofRows_eq (rows : Table) (width : Nat) (zoneCols : List Nat := [])
    (bloomCols : List Nat := []) (byteSize : Nat := 0) (bloomBits : Nat := 64)
    (hrect : ∀ r ∈ rows, r.length = width) :
    (ColumnarBatch.ofRows rows width zoneCols bloomCols byteSize bloomBits).toRows = rows := by
  apply List.ext_getElem
  · simp [ofRows, toRows]
  · intro i hi1 hi2
    simp only [ofRows, toRows, List.getElem_map, List.getElem_range]
    apply List.ext_getElem
    · simp [reconstructRow, hrect rows[i] (List.getElem_mem hi2)]
    · intro c hc1 hc2
      simp only [reconstructRow, List.getElem_map, List.getElem_range, cellAt]
      have hcw : c < width := by simpa [reconstructRow] using hc1
      have hclen : c < ((List.range width).map fun c =>
          ColumnChunk.ofCells (rows.map fun r => Row.atCol r c)).length := by simpa using hcw
      rw [List.getElem?_eq_getElem hclen, List.getElem_map, List.getElem_range]
      have hal : (ColumnChunk.ofCells (rows.map fun r => Row.atCol r c)).Aligned rows.length := by
        simp [ColumnChunk.Aligned, ColumnChunk.ofCells]
      dsimp only
      rw [ColumnChunk.readAt_eq_getD hal i]
      simp only [ColumnChunk.ofCells]
      have hi' : i < (rows.map fun r => Row.atCol r c).length := by simpa using hi2
      rw [List.getElem?_eq_getElem hi', List.getElem_map]
      simp only [Option.getD_some, Row.atCol, List.getElem?_eq_getElem hc2]

/-- Logical table represented by a sequence of concatenated columnar batches. -/
def concatBatches (bs : List ColumnarBatch) : Table :=
  bs.flatMap ColumnarBatch.toRows

end SummonDB.Storage
