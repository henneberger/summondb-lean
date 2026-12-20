import SummonDB.Storage.Columnar.LateMaterialize

namespace SummonDB.Storage

/-!
## Columnar Access Capability and Verified Fallback Interface (for 12 & 05 via 00)

Exposes:
- `ColumnarCapabilities`: pure capability flags for physical planning (12).
- `ColumnarAccessEstimate`: pure column-read, byte, and seek descriptors for cost
  pricing in 05 (avoiding any `Storage → Cost` import violation).
- `ColumnarProvider`: certified columnar storage provider with `concatBatches`
  and `Valid` proof obligations.
- `execFilterProjectWithColumnar` and `execFilterWithColumnar` with unconditional
  correctness theorems (`execFilterProjectWithColumnar_correct`,
  `execFilterWithColumnar_correct`) and verified fallback when columnar metadata is
  absent.
-/

/-- Storage capability flags exposed to physical planning (`12`) via `00`. -/
structure ColumnarCapabilities where
  supportsZonePruning : Bool := true
  supportsBloomPruning : Bool := true
  supportsLateMaterialize : Bool := true
  supportsDictExec : Bool := true
  supportsRleExec : Bool := true
  pageBytes : Nat := 4096
  deriving Repr, DecidableEq, Hashable

/-- Pure structural byte/seek descriptor for cost pricing in `05` (no `Cost` import). -/
structure ColumnarAccessDescriptor where
  totalWidth : Nat
  filterColsCount : Nat
  projectColsCount : Nat
  unionColsCount : Nat
  estimatedBytes : Nat
  estimatedSeeks : Nat
  deriving Repr, DecidableEq, Hashable

/-- Compute a pure `ColumnarAccessDescriptor` for a filter+project scan over a
columnar table of width `totalWidth` and `rowCount` rows (assuming `cellBytes` per cell). -/
def describeColumnarAccess (caps : ColumnarCapabilities) (totalWidth rowCount : Nat)
    (p : Pred) (es : List Expr) (cellBytes : Nat := 8) : ColumnarAccessDescriptor :=
  let fCols := predCols p
  let pCols := projectCols es
  let uCols := (fCols ++ pCols).eraseDups
  let readCols := if caps.supportsLateMaterialize then uCols.length else totalWidth
  let bytes := readCols * rowCount * cellBytes
  let seeks := if bytes == 0 then 0 else (bytes + max caps.pageBytes 1 - 1) / max caps.pageBytes 1
  { totalWidth := totalWidth
    filterColsCount := fCols.length
    projectColsCount := pCols.length
    unionColsCount := uCols.length
    estimatedBytes := bytes
    estimatedSeeks := seeks }

/-- Certified columnar batch provider for runtime execution (analogous to
`Execution.segments` in `Optimizer/Execution/Run.lean`). -/
abbrev ColumnarProvider :=
  (t : Table) → Option { bs : List ColumnarBatch // concatBatches bs = t ∧ ∀ b ∈ bs, b.Valid }

/-- Execute `project es (filter p t)` using late-materialized columnar batches when
available, with verified fallback to exact logical execution when absent. -/
def execFilterProjectWithColumnar (prov : ColumnarProvider) (p : Pred) (es : List Expr)
    (t : Table) : Table :=
  match prov t with
  | none => (t.filter (test p)).map (project es)
  | some bs => (lateMatSegments bs.val p es).1

theorem execFilterProjectWithColumnar_correct (prov : ColumnarProvider)
    (p : Pred) (es : List Expr) (t : Table) :
    execFilterProjectWithColumnar prov p es t = (t.filter (test p)).map (project es) := by
  unfold execFilterProjectWithColumnar
  cases h : prov t with
  | none => rfl
  | some bs =>
    dsimp only
    rw [lateMatSegments_eq_ref bs.val bs.property.2 p es, bs.property.1]

/-- Execute `filter p t` via columnar batches (reconstructing `0 .. width - 1`
only for surviving rows), with verified fallback to `t.filter (test p)`. -/
def execFilterWithColumnar (prov : ColumnarProvider) (p : Pred) (t : Table) : Table :=
  match prov t with
  | none => t.filter (test p)
  | some bs =>
    bs.val.flatMap fun b =>
      let ids := (List.range b.rowCount).filter fun id => b.testAt id p
      ids.map b.reconstructRow

theorem execFilterWithColumnar_correct (prov : ColumnarProvider) (p : Pred) (t : Table) :
    execFilterWithColumnar prov p t = t.filter (test p) := by
  unfold execFilterWithColumnar
  cases h : prov t with
  | none => rfl
  | some bs =>
    dsimp only
    rcases bs with ⟨batches, rfl, hvalid⟩
    unfold concatBatches
    rw [List.filter_flatMap]
    apply ListCompat.flatMap_congr
    intro b hb
    have hhw : b.columns.length = b.width := (hvalid b hb).1
    unfold ColumnarBatch.toRows
    rw [List.filter_map]
    congr 1
    apply List.filter_congr
    intro id _
    exact ColumnarBatch.testAt_eq_test_reconstructRow hhw id p

/-- Direct bridge to `DAG.Node.exec` for a fused `calc p es i` node over a
certified `ColumnarProvider`. -/
theorem exec_calc_withColumnar (prov : ColumnarProvider) (db : DB) (get : Nat → Table)
    (p : Pred) (es : List Expr) (i : Nat) :
    execFilterProjectWithColumnar prov p es (get i) = (DAG.Node.calc p es i).exec db get := by
  rw [execFilterProjectWithColumnar_correct]
  rfl

end SummonDB.Storage
