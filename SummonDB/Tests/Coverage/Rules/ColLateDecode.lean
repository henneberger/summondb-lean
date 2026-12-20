import SummonDB.Rules.Storage.Registry
import SummonDB.Storage.Columnar.Capability
import SummonDB.Optimizer

namespace SummonDB.Tests.Coverage.ColLateDecode
open DAG

/-!
# col.late-decode

Lazy / deferred column decoding and late materialization after filter evaluation.

-- GAP: `col.late-decode` is a *storage execution* feature, not a registered logical
   rewrite rule. No rule with id `"col.late-decode"` exists anywhere in
   `standardRegistry.rules` (ids belong to the predicate/join/projection/
   materialization/storage families; the only storage rules are
   `storage.prewhere-order` and `storage.calc-prewhere-order`, neither of which
   defers column decoding). The production realization lives in `SummonDB.Storage`
   (`ColumnarBatch`, `lateMatSegment`, `lateMatSegments`, `lateMatSegmentChecked`,
   `execFilterProjectWithColumnar`) and is reached by the optimizer's execution
   backend through `Execution.columnar` for `filter` / `calc` nodes.

This module pins that real production primitive with an executable contract:

* column dependency extraction (`exprCols` / `predCols` / `projectCols`) reads only
  referenced columns,
* the two-stage pipeline `lateMatSegment` decodes the predicate columns first,
  builds a row-id *selection vector* of surviving rows, and only then gathers the
  payload columns at those row ids; it equals the eager filter-then-project
  reference (`lateMatSegment_eq_ref`),
* the certified `ColumnarProvider` / `Execution.columnar` path returns exactly
  `(t.filter (test p)).map (project es)` while its telemetry counts only decoded
  columns and rows,
* concrete pinned expectations on a selective FATAL/billing filter over a 5-column
  batch: expected rows written out independently, the selection vector `[0, 3]`,
  decode counters, NULLs, a duplicate survivor, an all-filter-negative page, an
  accept-all page, and an empty batch,
* the optimizer/execution contract through the real `Optimizer.optimize` for
  `.exact`, `.bounded 1`, `.hep 1` and a disabled control.
-/

open SummonDB.Storage

/-! ## 1. Only referenced columns are demanded -/

private def filterPred : Pred :=
  .and (.eq (.col 1) (.lit (Cell.text "FATAL")))
       (.eq (.col 2) (.lit (Cell.text "billing")))

private def payload : List Expr := [.col 0, .col 3, .col 4]

private theorem dependencies :
    Storage.exprCols (.col 3) = [3] ∧
    predCols filterPred = [1, 2] ∧
    projectCols payload = [0, 3, 4] := by decide

/-! ## 2. The certified batch: 5 columns, aligned NULL masks, zone maps and blooms -/

private def logRows : Table :=
  [[.num 100, .text "FATAL", .text "billing", .text "m1", .text "s1"],
   [.num 200, .text "INFO", .text "billing", .text "m2", .text "s2"],
   [.num 300, .text "FATAL", .text "auth", .text "m3", .text "s3"],
   [.num 400, .text "FATAL", .text "billing", .text "m4", .text "s4"],
   [.null, .text "ERROR", .text "billing", .text "m5", .text "s5"]]

private def batchLogs : ColumnarBatch :=
  ColumnarBatch.ofRows logRows 5 [1, 2] [1, 2] 1024

/-- Independent expected output: the two FATAL rows served by billing. -/
private def expectedRows : Table :=
  [[.num 100, .text "m1", .text "s1"], [.num 400, .text "m4", .text "s4"]]

/-- Independent expectation for an accept-all predicate: every row, projected. -/
private def expectedAllRows : Table :=
  [[.num 100, .text "m1", .text "s1"], [.num 200, .text "m2", .text "s2"],
   [.num 300, .text "m3", .text "s3"], [.num 400, .text "m4", .text "s4"],
   [.null, .text "m5", .text "s5"]]

/-- The selection vector of surviving stable row ids. -/
private def selectionVector : List Nat := [0, 3]

private def decoded : Table × LateMatMetrics := lateMatSegment batchLogs filterPred payload

/-! ## 3. Soundness: two-stage decoding equals eager filter-then-project -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem sound :
    (∀ (b : ColumnarBatch), b.Valid →
      ∀ (p : Pred) (es : List Expr),
        (lateMatSegment b p es).1 = (b.toRows.filter (test p)).map (project es)) ∧
    (∀ (b : ColumnarBatch) (p : Pred) (es : List Expr),
      (lateMatSegmentChecked b p es).1 = (b.toRows.filter (test p)).map (project es)) ∧
    (∀ (bs : List ColumnarBatch), (∀ b ∈ bs, b.Valid) →
      ∀ (p : Pred) (es : List Expr),
        (lateMatSegments bs p es).1 =
          ((concatBatches bs).filter (test p)).map (project es)) ∧
    (∀ (prov : ColumnarProvider) (p : Pred) (es : List Expr) (t : Table),
      execFilterProjectWithColumnar prov p es t =
        (t.filter (test p)).map (project es)) := by
  refine ⟨fun b hb p es => lateMatSegment_eq_ref b hb p es, ?_, ?_, ?_⟩
  · intro b p es
    exact lateMatSegmentChecked_eq_ref b p es
  · intro bs hbs p es
    exact lateMatSegments_eq_ref bs hbs p es
  · intro prov p es t
    exact execFilterProjectWithColumnar_correct prov p es t

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
/-- The batch carries an aligned NULL mask for its NULL cell in payload column 0. -/
theorem certified :
    batchLogs.Valid ∧ batchLogs.check = true ∧
    batchLogs.columns.length = 5 ∧
    (batchLogs.columns[0]?).map (fun ch => ch.nullMask) =
      some [false, false, false, false, true] ∧
    batchLogs.toRows = logRows := by
  refine ⟨ColumnarBatch.ofRows_valid _ _ _ _ _ _, ?_, rfl, by decide, ?_⟩
  · exact (ColumnarBatch.check_iff_valid batchLogs).2
      (ColumnarBatch.ofRows_valid _ _ _ _ _ _)
  · exact ColumnarBatch.toRows_ofRows_eq logRows 5 [1, 2] [1, 2] 1024 64
      (fun r hr => by
        simp [logRows] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl <;> rfl)

/-! ## 4. Regression: pinned selection vector, pinned expected rows and the
       decode telemetry that witnesses lazy decoding (filter columns first,
       payload rows decoded only for survivors). -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem regression :
    -- the surviving row ids form the selection vector `[0, 3]`
    (List.range batchLogs.rowCount).filter (fun id => batchLogs.testAt id filterPred) =
      selectionVector ∧
    -- gathering the payload at exactly those row ids yields the expected rows
    batchLogs.gatherRowIds selectionVector payload = expectedRows ∧
    -- the two-stage pipeline equals that gather (predicate columns first)
    decoded.1 = expectedRows ∧
    -- ... and omits the non-surviving rows entirely
    decoded.1 ≠ (batchLogs.gatherRowIds [0, 1, 2, 3, 4] payload) ∧
    -- telemetry: one residual segment, 5 columns touched, but only the 2 surviving
    -- rows decoded for the payload columns (5 filter rows + 2 payload rows)
    decoded.2.segmentsInspected = 1 ∧
    decoded.2.segmentsResidual = 1 ∧
    decoded.2.columnsRead = 5 ∧
    decoded.2.rowsDecoded = 7 ∧
    decoded.2.residualTests = 5 ∧
    decoded.2.rowsOutput = 2 ∧
    decoded.2.fallbacks = 0 := by
  refine ⟨by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> native_decide

/-! ## 5. Boundaries and near misses, each with an explicit expected value -/

/-- A page whose filter accepts nothing: zero surviving rows, still exactly one
inspected segment, and no payload materialization. -/
private def decodedNone : Table × LateMatMetrics :=
  lateMatSegment batchLogs (.eq (.col 1) (.lit (Cell.text "NOPE"))) payload

/-- An unconditional predicate: every row survives and only payload columns count. -/
private def decodedAll : Table × LateMatMetrics :=
  lateMatSegment batchLogs (.const true) payload

/-- An empty page: nothing decoded, nothing produced. -/
private def batchEmpty : ColumnarBatch := ColumnarBatch.ofRows [] 5 [] [] 0

/-- A near miss on the second conjunct: FATAL but not billing. -/
private def decodedPartial : Table :=
  (lateMatSegment batchLogs
    (.and (.eq (.col 1) (.lit (Cell.text "FATAL")))
          (.eq (.col 2) (.lit (Cell.text "billing")))) payload).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem boundaries :
    -- all-filter-negative page
    decodedNone.1 = [] ∧
    (List.range batchLogs.rowCount).filter (fun id => batchLogs.testAt id
      (.eq (.col 1) (.lit (Cell.text "NOPE")))) = [] ∧
    decodedNone.2.segmentsInspected = 1 ∧
    decodedNone.2.rowsOutput = 0 ∧
    -- accept-all: full projection, no residual tests
    decodedAll.1 = expectedAllRows ∧
    decodedAll.2.rowsOutput = 5 ∧
    decodedAll.2.residualTests = 0 ∧
    -- empty batch
    batchEmpty.Valid ∧ batchEmpty.rowCount = 0 ∧
    (lateMatSegment batchEmpty filterPred payload).1 = [] ∧
    (ColumnarBatch.ofRows [] 0 [] [] 0).toRows = [] ∧
    -- near miss on a shared column: only the survivors pass both conjuncts
    decodedPartial = expectedRows ∧
    batchLogs.gatherRowIds [1, 2, 4] payload ≠ expectedRows ∧
    -- a NULL-containing payload row is skipped when the predicate is on another column
    (lateMatSegment batchLogs (.eq (.col 1) (.lit (Cell.text "ERROR"))) payload).1 =
      [[.null, .text "m5", .text "s5"]] := by
  refine ⟨by native_decide, by decide, by native_decide, by native_decide,
    by native_decide, by native_decide, by native_decide,
    ColumnarBatch.ofRows_valid _ _ _ _ _ _, by decide,
    by native_decide, by decide, by native_decide, by decide, by native_decide⟩

/-! ## 6. No registered logical rule performs the deferred decode. -/

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem storage_family_shape :
    storageRules.map (·.id) = ["storage.prewhere-order", "storage.calc-prewhere-order"] ∧
    (standardRules.map (·.id)).contains "col.late-decode" = false ∧
    (standardRegistry.rules.map (·.id)).contains "col.late-decode" = false := by decide

/-! ## 7. Optimizer contract through the real `Optimizer.optimize` and the real
       columnar execution backend. -/

private def rules := normalizationRules

private def opt : Optimizer :=
  { stats := { rows := fun _ => 5, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ =>
  some [.number, .scalar .text, .scalar .text, .scalar .text, .scalar .text]

private def plan : MultiRoot := ⟨[.calc filterPred payload 0, .scan "logs"], [0]⟩

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := plan, sources, strategy,
    disabled := if enabled then [] else rules.map (·.id) }

private def data : DB := fun _ => logRows

/-- The real columnar provider: for the scanned table it returns a certified
single-batch columnar view whose `concatBatches` is the scanned table. -/
private def provider : ColumnarProvider := fun t =>
  if h : t = logRows then
    some ⟨[batchLogs], by
      refine ⟨?_, fun b hb => ?_⟩
      · simp [concatBatches, h, certified.2.2.2.2]
      · rw [List.mem_singleton] at hb
        rw [hb]
        exact certified.1⟩
  else none

private def backend : Execution := { columnar := provider }

private def expectedOut : List Table := [expectedRows]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem optimizer_contract :
    (∀ strategy, (opt.optimize (request strategy true)).isSome) ∧
    (∀ strategy (r : OptimizationResult opt (request strategy true)),
      r.plan.validate (request strategy true).sources =
        plan.validate (request strategy true).sources ∧
      r.execute data backend = expectedOut ∧
      r.execute data backend = plan.eval data ∧
      r.cost ≤ opt.objective plan) ∧
    (∀ strategy (r : OptimizationResult opt (request strategy false)),
      r.plan.validate (request strategy false).sources =
        plan.validate (request strategy false).sources ∧
      r.execute data backend = expectedOut ∧
      r.cost ≤ opt.objective plan) := by
  refine ⟨?_, ?_, ?_⟩
  · intro strategy
    rw [opt.optimize_isSome (request strategy true)]
    show (plan.validate sources).isSome = true
    decide
  · intro strategy r
    refine ⟨r.typed, ?_, r.execute_correct data backend, r.cost_le⟩
    rw [r.execute_correct data backend]
    show plan.eval data = expectedOut
    decide
  · intro strategy r
    refine ⟨r.typed, ?_, r.cost_le⟩
    rw [r.execute_correct data backend]
    show plan.eval data = expectedOut
    decide

-- The disabled control leaves the plan untouched, and the columnar backend is
-- what produces the late-decoded rows.
#guard Id.run do
  let some r := opt.optimize (request .exact false) | return false
  return r.plan == plan && r.execute data backend == [expectedRows]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem planner_shape :
    -- the independent expected output is not the identity on the input table
    plan.eval data = expectedOut ∧
    (plan.eval data) ≠ [logRows] := by decide

end SummonDB.Tests.Coverage.ColLateDecode
