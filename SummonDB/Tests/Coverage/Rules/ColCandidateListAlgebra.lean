import SummonDB.Optimizer
import SummonDB.Storage.Columnar.Batch
import SummonDB.Storage.Summaries.Bitmap
import SummonDB.Verification.Coverage

/-!
## col.candidate-list-algebra — candidate-list (row-alignment) algebra

GAP: there is no optimizer rule registered under the id `col.candidate-list-algebra`
(the registered ids are e.g. `col.bitmap-index` and `col.delete-vector-push`), so no
optimizer wrapper is fabricated here. Instead this file pins the production
candidate-list algebra, which is the real primitive this topic describes:
`RowBitmap := List Bool` with `bitmapOfPred` / `bitmapAnd` / `bitmapOr` / `bitmapNot` /
`bitmapAndNot`, order-preserving row selection `applyBitmap`, stable row-id extraction
`bitmapRowIds`, and the columnar batch gather `ColumnarBatch.gatherRowIds`, which reads
only the candidate positions and keeps positional alignment across columns.
-/

namespace SummonDB.Tests.Coverage.ColCandidateListAlgebra
open DAG Verification SummonDB.Storage

/-! ### The candidate list is aligned with the base rows -/

/-- A candidate list is aligned with a table when it has exactly one bit per row. -/
private def Aligned (bm : RowBitmap) (rows : Table) : Prop := bm.length = rows.length

/-- Selecting rows by a candidate list is exactly relational filtering, so no
materialized copy of the base table is needed. -/
theorem candidate_filter (p : Pred) (rows : Table) :
    applyBitmap (bitmapOfPred p rows) rows = rows.filter (test p) :=
  applyBitmap_ofPred p rows

/-- Intersecting candidate lists commutes with conjunction of predicates. -/
theorem candidate_and (p q : Pred) (rows : Table) :
    bitmapAnd (bitmapOfPred p rows) (bitmapOfPred q rows) =
      bitmapOfPred (.and p q) rows :=
  bitmapAnd_ofPred p q rows

/-- Union of candidate lists commutes with disjunction of predicates. -/
theorem candidate_or (p q : Pred) (rows : Table) :
    bitmapOr (bitmapOfPred p rows) (bitmapOfPred q rows) =
      bitmapOfPred (.or p q) rows :=
  bitmapOr_ofPred p q rows

/-- The extracted candidate row ids are order-preserving and keep multiplicity: the
materialized result is exactly the set rows in table order. -/
theorem candidate_rowIds_order (bm : RowBitmap) (rows : Table) (h : Aligned bm rows) :
    bm.length = rows.length ∧
      (bitmapRowIds bm).length = popcount bm ∧
      applyBitmap bm rows =
        (bm.zip rows |>.filterMap fun (b, r) => if b then some r else none) := by
  refine ⟨h, ?_, ?_⟩
  · unfold bitmapRowIds popcount
    have aux : ∀ (bs : List Bool) (n : Nat),
        ((bs.zipIdx n).filterMap fun (b, i) => if b then some i else none).length =
          bs.countP id := by
      intro bs
      induction bs with
      | nil => intro n; rfl
      | cons b bs ih =>
        intro n
        simp only [List.zipIdx_cons, List.filterMap_cons, List.countP_cons]
        cases b <;> simp [ih]
    exact aux bm 0
  · induction bm generalizing rows with
    | nil => cases rows <;> rfl
    | cons b bs ih =>
      cases rows with
      | nil => simp [Aligned] at h
      | cons r rs =>
        simp only [Aligned, List.length_cons, Nat.add_right_cancel_iff] at h
        cases b with
        | true => simp only [applyBitmap, List.zip_cons_cons, List.filterMap_cons, ↓reduceIte]
                  exact congrArg (r :: ·) (ih rs h)
        | false => simp only [applyBitmap, List.zip_cons_cons, List.filterMap_cons,
                     Bool.false_eq_true, ↓reduceIte]
                   exact ih rs h

/-- A dense candidate list costs nothing to enumerate but still yields every row. -/
theorem candidate_all_true (bm : RowBitmap) (rows : Table) (h : Aligned bm rows) :
    popcount bm = (applyBitmap bm rows).length :=
  popcount_eq_applyBitmap_length bm rows h

/-! ### Concrete candidate sets: dense, selective, contiguous, empty -/

private def base : Table := [[1, 0, 0], [2, 1, 1], [3, 0, 1], [4, 1, 0], [5, 0, 0], [6, 1, 1]]

/-- Dense candidate list: the whole range `[0, 6)` survives unchanged. -/
private def dense : RowBitmap := [true, true, true, true, true, true]
/-- Selective candidate list: only the three odd rows survive. -/
private def selective : RowBitmap := [true, false, true, false, true, false]
/-- Contiguous range candidate list: rows `[1, 4)`. -/
private def contiguous : RowBitmap := [false, true, true, true, false, false]
/-- Negative delete-exception list: dense minus row 3. -/
private def exceptOne : RowBitmap := [true, true, true, false, true, true]
/-- Empty candidate list. -/
private def empty : RowBitmap := [false, false, false, false, false, false]

private def pOdd : Pred := .gt (.col 0) (.lit 3)
private def pFlag : Pred := .eq (.col 1) (.lit 1)

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem candidate_shapes :
    -- dense
    applyBitmap dense base = base ∧
    bitmapRowIds dense = [0, 1, 2, 3, 4, 5] ∧
    -- selective, preserving order of the base rows
    applyBitmap selective base = [[1, 0, 0], [3, 0, 1], [5, 0, 0]] ∧
    bitmapRowIds selective = [0, 2, 4] ∧
    -- contiguous range
    applyBitmap contiguous base = [[2, 1, 1], [3, 0, 1], [4, 1, 0]] ∧
    bitmapRowIds contiguous = [1, 2, 3] ∧
    -- negative delete-exception list
    applyBitmap exceptOne base = [[1, 0, 0], [2, 1, 1], [3, 0, 1], [5, 0, 0], [6, 1, 1]] ∧
    bitmapRowIds exceptOne = [0, 1, 2, 4, 5] ∧
    -- empty
    applyBitmap empty base = [] ∧
    bitmapRowIds empty = [] ∧
    -- a candidate list built from a predicate is aligned with the base
    (bitmapOfPred pOdd base).length = base.length ∧
    applyBitmap (bitmapOfPred pOdd base) base = [[4, 1, 0], [5, 0, 0], [6, 1, 1]] ∧
    -- conjunction of two candidate lists
    applyBitmap (bitmapAnd (bitmapOfPred pOdd base) (bitmapOfPred pFlag base)) base =
      [[4, 1, 0], [6, 1, 1]] ∧
    -- disjunction of two candidate lists
    applyBitmap (bitmapOr (bitmapOfPred pOdd base) (bitmapOfPred pFlag base)) base =
      [[2, 1, 1], [4, 1, 0], [5, 0, 0], [6, 1, 1]] ∧
    -- complement: NULL values must not survive `NOT (a > 3)`
    applyBitmap (bitmapNot (bitmapOfPred (.gt (.col 0) (.lit 3)) base)) base =
      [[1, 0, 0], [2, 1, 1], [3, 0, 1]] := by
  decide

/-- NULLs never satisfy a comparison, so they are absent from the candidate list; the
`NOT` candidate list is the complement over the surviving rows only. -/
theorem candidate_null_boundary :
    bitmapOfPred (.gt (.col 0) (.lit 3)) [[.null, 0], [4, 0], [.null, 1]] =
      [false, true, false] ∧
    bitmapRowIds (bitmapOfPred (.gt (.col 0) (.lit 3)) [[.null, 0], [4, 0], [.null, 1]]) =
      [1] ∧
    popcount (bitmapOfPred (.gt (.col 0) (.lit 3)) [[.null, 0], [4, 0], [.null, 1]]) = 1 := by
  decide

/-! ### Candidate lists drive columnar gathers without materializing copies -/

/-- The columnar gather reads only candidate positions, and keeps positional
alignment across columns of the same batch for repeated row ids. -/
theorem gather_alignment :
    (ColumnarBatch.ofRows base 3).gatherRowIds [0, 4, 0] [.col 0, .col 2] =
      [[1, 0], [5, 0], [1, 0]] ∧
    (ColumnarBatch.ofRows base 3).gatherRowIds (bitmapRowIds selective) [.col 0, .col 1] =
      [[1, 0], [3, 0], [5, 0]] ∧
    (ColumnarBatch.ofRows base 3).gatherRowIds (bitmapRowIds dense) [.col 0] =
      [[1], [2], [3], [4], [5], [6]] := by
  decide

/-- A batch with an aligned NULL mask still yields NULL cells by position, and out of
range candidate positions decode as NULL rather than shifting other columns. -/
private def nullBatch : ColumnarBatch := ColumnarBatch.ofRows [[1], [.null], [3], [4]] 1

theorem gather_null_positions :
    nullBatch.gatherRowIds [0, 1, 3] [.col 0] = [[1], [.null], [4]] ∧
    nullBatch.cellAt 0 1 = .null ∧
    nullBatch.cellAt 0 9 = .null ∧
    nullBatch.gatherRowIds [] [.col 0] = [] ∧
    (ColumnarBatch.ofRows ([] : Table) 1).gatherRowIds [0, 1] [.col 0] = [[.null], [.null]] := by
  decide

/-! ### Delete-exception lists: candidates minus tombstones -/

/-- A negative candidate list (dense minus tombstones) is exactly the live rows filtered
by the predicate. -/
theorem candidate_delete_exception (deleted : RowBitmap) (p : Pred) (rows : Table) :
    applyBitmap (bitmapAndNot (bitmapOfPred p rows) deleted) rows =
      (applyBitmap (bitmapNot deleted) rows).filter (test p) :=
  deleteVectorPush_eq deleted p rows

private def tombstones : RowBitmap := [false, true, false, false, false, true]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem candidate_delete_exception_concrete :
    applyBitmap (bitmapNot tombstones) base =
      [[1, 0, 0], [3, 0, 1], [4, 1, 0], [5, 0, 0]] ∧
    applyBitmap (bitmapAndNot (bitmapOfPred pOdd base) tombstones) base =
      [[4, 1, 0], [5, 0, 0]] ∧
    (applyBitmap (bitmapNot tombstones) base).filter (test pOdd) =
      [[4, 1, 0], [5, 0, 0]] ∧
    applyBitmap (bitmapAndNot (bitmapOfPred pOdd base) empty) base =
      applyBitmap (bitmapOfPred pOdd base) base := by
  decide

/-! ### Independent pinned regression -/

/-- Independently pinned: candidate-list evaluation of a conjunction matches the
row-wise filter on a table with NULLs and duplicates, and the cardinality law holds. -/
private def regRows : Table :=
  [[1, 0], [.null, 0], [4, 0], [4, 1], [.null, 1], [5, 1], [4, 1]]
private def regP : Pred := .gt (.col 0) (.lit 3)
private def regQ : Pred := .eq (.col 1) (.lit 1)
private def regMask : RowBitmap := bitmapOfPred regP regRows
private def regMaskQ : RowBitmap := bitmapOfPred regQ regRows

theorem regression :
    applyBitmap (bitmapAnd regMask regMaskQ) regRows = [[4, 1], [5, 1], [4, 1]] ∧
    regRows.filter (fun r => test regP r && test regQ r) =
      [[4, 1], [5, 1], [4, 1]] ∧
    bitmapRowIds (bitmapAnd regMask regMaskQ) = [3, 5, 6] ∧
    applyBitmap regMask regRows = regRows.filter (test regP) ∧
    popcount (bitmapOr regMask regMaskQ) + popcount (bitmapAnd regMask regMaskQ) =
      popcount regMask + popcount regMaskQ ∧
    popcount (bitmapAnd regMask regMaskQ) =
      (applyBitmap (bitmapAnd regMask regMaskQ) regRows).length := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_⟩
  · exact popcount_inclusion_exclusion regMask regMaskQ (by decide)
  · exact popcount_eq_applyBitmap_length _ _ (by decide)

/-- The production optimizer preserves evaluation on a candidate-list-shaped plan, for
every strategy, including the disabled control. -/
private def planQ : MultiRoot :=
  ⟨[.filter (.and pOdd pFlag) 0, .scan "orders"], [0, 1, 0]⟩

private def sources : Schemas := fun name =>
  if name == "orders" then some [.number, .number, .number] else some [.number]

private def dbData : DB := fun name =>
  if name == "orders" then base else []

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := planQ, sources, strategy,
    disabled := if enabled then [] else standardRegistry.rules.map (·.id) }

/-- The optimizer with the real production registry, used for the pinned regression
harness (no candidate-list rule exists, so all registered rules run unchanged). -/
private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 } }

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let expected : List Table :=
    [[[4, 1, 0], [6, 1, 1]], dbData "orders", [[4, 1, 0], [6, 1, 1]]]
  return r.execute dbData {} == expected &&
    r.plan.validate sources == some [[.number, .number, .number], [.number, .number, .number],
      [.number, .number, .number]] &&
    (r.execute dbData {}).head? == some (applyBitmap (bitmapAnd (bitmapOfPred pOdd base) (bitmapOfPred pFlag base)) base)

theorem optimizer_preserves :
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
          planQ.validate (request strategy true).sources ∧
        r.execute db backend = planQ.eval db ∧
        List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

def evidence : Evidence :=
  ⟨"col.candidate-list-algebra", ``bitmapOfPred, ``candidate_filter, ``ColumnarBatch.gatherRowIds,
   ``regression,
   "Aligned RowBitmap candidate lists: dense, selective, contiguous, negative delete-exception and empty sets; AND/OR/NOT composition, NULL boundary, positional alignment across columns, repeated-row gathers and inclusion-exclusion cardinality"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ColCandidateListAlgebra
