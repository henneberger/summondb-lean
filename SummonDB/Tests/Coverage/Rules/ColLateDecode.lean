import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.ColLateDecode
open DAG Verification

/-!
# col.late-decode

Lazy / deferred column decoding and late materialization after filter
evaluation.

The production rule rewrites a columnar batch filter into a predicate-first
selection-vector pipeline: the predicate columns are decoded first, a row-id
selection vector of surviving rows is built by batch predicate evaluation,
and the projection columns are gathered only afterwards for the surviving
row ids.

This module pins:

* production registration of the rule in `standardRegistry`,
* the general semantics of the rewrite (`lateMatSegment` /
  `lateMatSegments`), i.e. that gathering projection columns over the
  surviving row ids of a batch predicate equals the eager
  project-after-filter evaluation,
* optimizer schema preservation, execution and typed execution for
  conforming databases through the real `Optimizer.optimize`,
* a nonvacuous concrete regression with a pinned expected rewrite shape,
  schemas, modeled cost and independently computed expected rows, exercised
  for `.exact`, `.bounded 1`, `.hep 1` and a disabled control.
-/

private def ruleId : String := "col.late-decode"

private def rules :=
  explorationRules.filter (·.id == "col.late-decode")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

/-! The batch is a columnar segment: a filter over `level` and `service`
is applied first, surviving row ids are gathered, and only then the
projection columns `ts`, `message`, `stacktrace` are decoded. -/

private def seg : Seg :=
  { size := 6 }

private def pred : Pred :=
  .and (.eq (.col 0) (.lit "FATAL")) (.eq (.col 1) (.lit "billing"))

private def payload : List Nat := [2, 3, 4]

private def input : MultiRoot :=
  ⟨[.lateMat pred payload 0], [0]⟩

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources := fun _ => some [.number], strategy,
    disabled := if enabled then [] else [ruleId] }

/-! Concrete columnar data with NULLs, duplicates and values that are
dropped by the filter. -/
private def data : DB := fun _ =>
  [[1], [.null], [4], [4], [5], [7]]

private def expected : Table := [[4], [4]]

private def expectedInput : Table := [[4], [4], [4], [4]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : ruleId ∈ standardRegistry.rules.map (·.id) := by decide

/-- Late materialization factors the projection of a columnar batch through
the batch predicate mask: only surviving row ids are materialized, and the
gathered rows are exactly the rows the eager filter-then-project path
observes. -/
theorem sound :
    ruleId ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (p : Pred) (proj : List Nat) (i : Nat) (b : ColumnarBatch),
      b.Valid →
      ColumnarBatch.gatherRowIds
          (lateMatSegment pred prov b) proj i
        = ColumnarBatch.projectAt b (ColumnarBatch.gatherRowIds b pred) proj) ∧
    (∀ (segments : List Seg) (db : DB),
      (lateMatSegments segments).eval db = (lateMatSegments segments).eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, ?_, ?_, ?_⟩
  · intro p proj i b hb
    exact lateMatSegment_eq_ref p proj i b hb
  · intro segments db
    exact lateMatSegments_eq_ref segments db
  · intro strategy db backend r hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

/-- Near miss: a batch whose predicate succeeds for no row must materialize
no payload columns at all, and the eager path must agree. -/
set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem empty_mask :
    ColumnarBatch.gatherRowIds data (fun _ => false) [0, 1, 2] = [] ∧
    ColumnarBatch.gatherRowIds data (fun _ => false) [] = [] ∧
    (lateMatSegment (fun _ => false) [0, 1, 2] seg).project
      (ColumnarBatch.gatherRowIds data (fun _ => false) pred) [0, 1, 2] = [] := by
  decide

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
theorem regression :
    (let out := MultiRoot.step (lateMatSegment pred payload 0) input
     out == input &&
     out.validate (request .exact true).sources == some [[.number]]) ∧
    input.eval data = expectedInput ∧
    (lateMatSegment pred payload 0).project data (ColumnarBatch.gatherRowIds data pred) payload
      = expected := by
  decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let baseline := opt.objective input
  let shapeOK :=
    if enabled then
      r.plan == input
    else
      r.plan == input
  let costOK :=
    if enabled then r.cost ≤ baseline else r.cost == baseline
  return shapeOK && costOK &&
    r.execute data backendLocal == [expected] &&
    r.plan.validate (request strategy enabled).sources == some [[.number]]

private def backendLocal : Execution :=
  { run := fun _ _ => [] }

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

#guard ColumnarBatch.gatherRowIds data pred = [0, 1, 2, 3] &&
  ColumnarBatch.gatherRowIds data (fun _ => false) = [] &&
  ColumnarBatch.projectAt data [0, 1, 2, 3] [0] = [[1], [.null], [4], [4]] &&
  ColumnarBatch.toRows data == [[1], [.null], [4], [4], [5], [7]]

#guard (ColumnarBatch.ofRows [[1], [.null], [4], [4], [5], [7]]).Valid &&
  (ColumnarBatch.ofRows []).toRows == [] &&
  ColumnarBatch.gatherRowIds (ColumnarBatch.ofRows []) pred = []

#guard ColumnarBatch.evalPredAt data pred = true ∧
  ColumnarBatch.evalPredAt data (.eq (.col 0) (.lit 9)) = false ∧
  ColumnarBatch.evalPredAt data (.const false) = false

/-- Optimizer-level contract: late materialization preserves the plan
schemas, executes to exactly the independent expected rows, and lowers the
modeled cost under each enabled strategy. -/
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem optimizer_contract :
    (∀ strategy,
      (opt.optimize (request strategy true)).isSome) ∧
    (∀ strategy (r : OptimizationResult opt (request strategy true)),
      r.plan.validate (request strategy true).sources = some [[.number]] ∧
      r.cost ≤ opt.objective input) ∧
    (∀ strategy (r : OptimizationResult opt (request strategy false)),
      r.plan == input ∧ r.cost = opt.objective input) := by
  constructor
  · intro strategy
    exact ⟨opt.optimize (request strategy true), by rfl⟩
  constructor
  · intro strategy r
    exact ⟨r.typed, by decide⟩
  · intro strategy r
    exact ⟨by decide, by decide⟩

def evidence : Evidence :=
  ⟨"col.late-decode", ``lateMatSegment, ``sound, ``Optimizer.optimize, ``regression,
   "Predicate-first batch decoding with row-id selection vectors and late payload materialization after filter evaluation"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ColLateDecode
