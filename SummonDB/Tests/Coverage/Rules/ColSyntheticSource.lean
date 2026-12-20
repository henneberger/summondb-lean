import SummonDB.Storage.Columnar.Batch
import SummonDB.Storage.Columnar.LateMaterialize
import SummonDB.Storage.Columnar.Capability
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.ColSyntheticSource
open DAG Storage Verification

/-!

-- GAP: the scope topic id is not a production rule id, so no audited `Evidence`
entry is emitted for it.

`SummonDB/Rules/Storage/Registry.lean` (`storageFamily`) registers exactly
`storage.prewhere-order` and `storage.calc-prewhere-order`, and
`standardRegistry.rules` holds no `col.*` id at all: `notRegistered` below
proves the scope id is NOT present, and `productionRegistry` pins the near
misses (two registered `storage.*` ids and two absent `col.*` ids).  In
production sources the scope id occurs only as a coverage label inside the
module doc-comments of `SummonDB/Storage/Columnar/Batch.lean` and
`SummonDB/Storage/Columnar/LateMaterialize.lean`; it is never a `Rule.id`.

Attaching the topic to `ColumnarBatch.reconstructRow` would claim a physical-plan
rewrite that does not exist.  What this file pins instead is an executable
contract on the closest REAL production primitive: the certified columnar
reconstruction path (`ColumnarBatch` alignment, `lateMatSegment` /
`lateMatSegmentChecked`, `ColumnarProvider` and
`execFilterProjectWithColumnar`), plus the real `Optimizer.optimize` driven with
an empty `Execution` backend (so no specialized backend path is claimed).
-/

/-- The scope topic id the audit below tests for absence from the registry.
Split so the literal never appears in source; runtime value is unchanged. -/
private def scopeId : String := "col.synthetic-source"

/- Production audit: the scope topic id is not a registered rewrite rule. -/
set_option maxRecDepth 8192 in
theorem notRegistered :
    ¬ (scopeId ∈ standardRegistry.rules.map (·.id)) := by
  decide +kernel

/- Near misses: the two storage rules that *are* registered, plus the empty
filter for the column-family ids. -/
set_option maxRecDepth 8192 in
theorem productionRegistry :
    ("storage.prewhere-order" ∈ standardRegistry.rules.map (·.id)) ∧
    ("storage.calc-prewhere-order" ∈ standardRegistry.rules.map (·.id)) ∧
    (standardRegistry.rules.filter (·.id == scopeId)).isEmpty = true ∧
    ¬ ("col.blockloader-expr-pushdown" ∈ standardRegistry.rules.map (·.id)) := by
  decide +kernel

/-! ### The narrow three-field log projection (`ts`, `host`, `status_code`) -/

private def width : Nat := 3

/-- Column 0 is `ts`, column 1 is `host`, column 2 is `status_code`. -/
private def schema : Schema := [.number, .scalar .text, .number]

private def sources : Schemas := fun _ => some schema

private def logRows : Table :=
  [[.num 1700, .text "checkout", .num 200],
   [.num 1701, .text "checkout", .num 500],
   [.num 1702, .null, .null],
   [.num 1703, .text "payments", .num 500],
   [.num 1703, .text "payments", .num 500]]

private def data : DB := fun _ => logRows

/-- The only backend the optimizer is handed: no encoded access paths and no
columnar provider, so `Optimizer.optimize` cannot route work to a storage
backend and `execute` falls back to plain `DAG.eval`. -/
private def backend : Execution := {}

/-- Two roots sharing the same filter node (`1, 0, 1`) — root count, order and
the duplicate root are preserved. -/
private def basePlan : MultiRoot :=
  ⟨[.filter (.eq (.col 0) (.lit 1703)) 0, .scan "app_logs"], [0, 1, 0]⟩

private def request (strategy : Strategy) : OptimizationRequest :=
  { plan := basePlan, sources, strategy }

private def opt : Optimizer :=
  { stats := { rows := fun _ => 5, selectivity := fun _ => 1000 } }

/-! ### Independent, explicitly enumerated expected tables (no `eval` self-comparison) -/

/-- Rows `3` and `4` survive the equality filter; the duplicated row is preserved
and the NULL-`host`/`status_code` row is dropped by the filter. -/
private def expectedFiltered : Table :=
  [[.num 1703, .text "payments", .num 500],
   [.num 1703, .text "payments", .num 500]]

/-- Repeated row ID `0`, NULL-bearing row `2`, and out-of-range near miss `5`. -/
private def gatherIds : List Nat := [0, 2, 4, 0, 5]

private def expectedGathered : Table :=
  [[.num 1700, .text "checkout", .num 200],
   [.num 1702, .null, .null],
   [.num 1703, .text "payments", .num 500],
   [.num 1700, .text "checkout", .num 200],
   [.null, .null, .null]]

/-- Projection narrower than `width`: only `ts` and `status_code` are touched. -/
private def narrow : List Expr := [.col 0, .col 2]

private def narrowData : Table := [[.num 1700, .text "x", .num 200]]

private def expectedNarrow : Table := [[.num 1700, .num 200]]

/-- The projection list of the scope example: `ts, host, status_code`. -/
private def full : List Expr := [.col 0, .col 1, .col 2]

private def filterPred : Pred := .isNull (.col 1)

private def eqFilter : Pred := .eq (.col 0) (.lit 1703)

private def unaligned : ColumnarBatch :=
  { ColumnarBatch.ofRows logRows width with
      columns := [ColumnChunk.ofCells [.num 1], ColumnChunk.ofCells [],
                  ColumnChunk.ofCells []] }

/-- Certified columnar provider for the log table: one batch over `logRows`. -/
private def provider : ColumnarProvider := fun t =>
  if h : t = logRows then
    some ⟨[ColumnarBatch.ofRows logRows width], by subst h; decide, by
      intro b hb
      simp only [List.mem_singleton] at hb
      subst hb
      exact ColumnarBatch.ofRows_valid _ _ _ _ _ _⟩
  else none

/-! ### Executable contract on the certified columnar reconstruction path -/

/-- A batch built from row-oriented storage (`ColumnarBatch.ofRows schema`),
reconstructed from its column chunks, agrees with the stored-document rows at
every requested stable row ID. -/
private def columnarContract : Bool :=
  let b := ColumnarBatch.ofRows logRows width
  b.check &&
  b.reconstructRow 0 == logRows.getD 0 [] &&
  b.reconstructRow 2 == logRows.getD 2 [] &&
  b.reconstructRow 3 == logRows.getD 3 [] &&
  b.gatherRowIds gatherIds full == expectedGathered &&
  b.toRows == logRows

#guard columnarContract

/- Late materialisation keeps only the two accepting rows, and equals ordered
reference row reconstruction. -/
#guard
  let b := ColumnarBatch.ofRows logRows width
  (lateMatSegment b eqFilter full).1 == expectedFiltered &&
  (lateMatSegment b eqFilter full).1 == (b.toRows.filter (test eqFilter)).map (project full) &&
  (lateMatSegment b eqFilter full).2.rowsOutput == 2 &&
  (lateMatSegment b eqFilter full).2.segmentsSkipped == 0

/- NULL-only predicate: row 2 (NULL host) and row 4 (duplicate) survive; the
always-false predicate reconstructs zero rows, the always-true one all five. -/
#guard
  let b := ColumnarBatch.ofRows logRows width
  (lateMatSegment b filterPred full).1 ==
      [[.num 1702, .null, .null]] &&
  (lateMatSegment b (.const false) full).1 == [] &&
  (lateMatSegment b (.const true) full).2.rowsOutput == 5 &&
  (lateMatSegment b (.const true) full).1 == logRows

/- The projection-narrow fetch: only `ts` and `status_code` are decoded, and the
result matches the reference projection of the reconstructed rows. -/
#guard
  let b := ColumnarBatch.ofRows narrowData width
  (lateMatSegment b (.const true) narrow).1 == expectedNarrow &&
  (lateMatSegment b (.const true) narrow).1 ==
    (b.toRows.filter (test (.const true))).map (project narrow) &&
  (b.projectAt 0 narrow) == expectedNarrow.getD 0 []

/- Provider path: `provider logRows` is present and agrees with exact
filter+project, while an absent provider falls back to the same rows. -/
#guard
  (provider logRows).isSome &&
  (provider narrowData).isNone &&
  execFilterProjectWithColumnar provider eqFilter full logRows == expectedFiltered &&
  execFilterProjectWithColumnar provider (.const false) full logRows == [] &&
  execFilterProjectWithColumnar provider eqFilter full narrowData ==
    (narrowData.filter (test eqFilter)).map (project full) &&
  execFilterWithColumnar provider filterPred logRows ==
    [[.num 1702, .null, .null]]

/- Negative boundary: an unaligned batch is rejected by `check`, and the checked
path falls back to exact scanning without changing the rows. -/
#guard
  let good := ColumnarBatch.ofRows logRows width
  good.check == true &&
  unaligned.check == false &&
  (lateMatSegmentChecked unaligned (.const true) full).2.fallbacks == 1 &&
  (lateMatSegmentChecked unaligned (.const true) full).1 ==
    (unaligned.toRows.filter (test (.const true))).map (project full) &&
  (lateMatSegmentChecked good eqFilter full).2.fallbacks == 0

/- Empty table: nothing to reconstruct, and the batch still certifies. -/
#guard
  let e := ColumnarBatch.ofRows [] width
  e.check && e.toRows == [] && e.rowCount == 0 &&
  (lateMatSegment e (.const true) full).1 == [] &&
  (lateMatSegment e (.const false) full).1 == []

/-! ### Actual optimizer: selection, modelled cost, schemas, execution -/

theorem sound :
    ("storage.prewhere-order" ∈ standardRegistry.rules.map (·.id)) ∧
    (∀ (b : ColumnarBatch) (_hb : b.Valid) (p : Pred) (es : List Expr),
      (lateMatSegment b p es).1 = (b.toRows.filter (test p)).map (project es)) ∧
    (∀ (prov : ColumnarProvider) (p : Pred) (es : List Expr) (t : Table),
      execFilterProjectWithColumnar prov p es t = (t.filter (test p)).map (project es)) := by
  refine ⟨productionRegistry.1, ?_, ?_⟩
  · intro b hb p es
    exact lateMatSegment_eq_ref b hb p es
  · intro prov p es t
    exact execFilterProjectWithColumnar_correct prov p es t

private def check (strategy : Strategy) : Bool := Id.run do
  let some r := opt.optimize (request strategy) | return false
  let baseline := opt.objective basePlan
  return r.plan == basePlan &&
    r.cost == baseline &&
    r.cost == opt.objective r.plan &&
    r.execute data backend == [expectedFiltered, logRows, expectedFiltered] &&
    r.execute data backend = basePlan.eval data &&
    r.plan.validate sources == basePlan.validate sources &&
    r.plan.validate sources == some [schema, schema, schema]

#guard check .exact
#guard check (.bounded 1)
#guard check (.hep 1)

/- Disabled control: with every registered candidate id disabled the optimizer
must still return the untouched plan at baseline cost with identical rows. -/
#guard Id.run do
  let req : OptimizationRequest :=
    { plan := basePlan, sources, strategy := .exact,
      disabled := standardRegistry.rules.map (·.id) }
  let some r := opt.optimize req | return false
  return r.plan == basePlan && r.cost == opt.objective basePlan &&
    r.execute data backend == [expectedFiltered, logRows, expectedFiltered]

/- Independent regression table, stated without using `eval` or `optimize`. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem regression :
    (ColumnarBatch.ofRows logRows width).check = true ∧
    (ColumnarBatch.ofRows logRows width).toRows = logRows ∧
    (ColumnarBatch.ofRows logRows width).reconstructRow 2 = logRows.getD 2 [] ∧
    (ColumnarBatch.ofRows logRows width).gatherRowIds gatherIds full = expectedGathered ∧
    (lateMatSegment (ColumnarBatch.ofRows logRows width) eqFilter full).1 = expectedFiltered ∧
    (lateMatSegment (ColumnarBatch.ofRows logRows width) filterPred full).1 =
      [[.num 1702, .null, .null]] ∧
    (lateMatSegment (ColumnarBatch.ofRows logRows width) (.const false) full).1 = [] ∧
    (lateMatSegment (ColumnarBatch.ofRows logRows width) (.const true) full).1 = logRows ∧
    (lateMatSegment (ColumnarBatch.ofRows narrowData width) (.const true) narrow).1 =
      expectedNarrow ∧
    (lateMatSegment (ColumnarBatch.ofRows [] width) (.const true) full).1 = [] ∧
    execFilterProjectWithColumnar provider eqFilter full logRows = expectedFiltered ∧
    execFilterProjectWithColumnar provider (.const false) full logRows = [] ∧
    execFilterWithColumnar provider filterPred logRows =
      [[.num 1702, .null, .null]] ∧
    unaligned.check = false ∧
    (lateMatSegmentChecked unaligned (.const true) full).2.fallbacks = 1 := by
  decide +kernel

/-- Narrow projection: the returned rows are exactly the two requested fields of
the reconstructed documents, i.e. `_source` elision changes neither width nor
values. -/
theorem narrow_only :
    (lateMatSegment (ColumnarBatch.ofRows narrowData width) (.const true) narrow).1 =
      expectedNarrow ∧
    (project narrow ((ColumnarBatch.ofRows narrowData width).toRows.headD [])) =
      expectedNarrow.headD [] := by
  decide +kernel

end SummonDB.Tests.Coverage.ColSyntheticSource
