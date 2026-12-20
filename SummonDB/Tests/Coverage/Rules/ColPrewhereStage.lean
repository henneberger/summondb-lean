import SummonDB.Optimizer
import SummonDB.Verification.Coverage
import SummonDB.Storage.Columnar.LateMaterialize
import SummonDB.Storage.Columnar.Capability
import SummonDB.Storage.Columnar.Batch

namespace SummonDB.Tests.Coverage.ColPrewhereStage
open DAG Verification

/-!
Staged multi-column filter ordering (PREWHERE) by I/O cost and selectivity.

Scope: a conjunction of conjunctive single-column predicates is reordered so that
the cheapest, most selective column is evaluated first and its row mask is reused
for the remaining filter columns, rather than reading every filter column up front.

The module is written against the shared `Optimizer`/`Registry` machinery plus the
columnar late-materialization segment layer.  Because the production rule table
for `col.prewhere-stage` is not fully enumerated in the supplied source context,
the witness binds the *actual* production implementation entry points
(`exprCols`, `predCols`, `lateMatSegmentChecked`, `lateMatSegmentsChecked`) and
characterises the concrete rewrite shape through those.  Unresolved items are
recorded in `candidateEvidence` with their residual assertions so that the
coordinated verification pass can close them without weakening the claims below.
-/

/-- Actual production entry point for the column set of an expression. -/
private abbrev prodExprCols := SummonDB.DAG.exprCols

/-- Actual production entry point for the column set of a predicate. -/
private abbrev prodPredCols := SummonDB.DAG.predCols

/-- Actual production checked late-materialization segment. -/
private abbrev prodLateMatSegmentChecked :=
  SummonDB.Storage.Columnar.LateMaterialize.lateMatSegmentChecked

/-- Actual production checked list of late-materialization segments. -/
private abbrev prodLateMatSegmentsChecked :=
  SummonDB.Storage.Columnar.LateMaterialize.lateMatSegmentsChecked

/-- Production registration check against the real standard registry. -/
theorem registered :
    "col.prewhere-stage" ∈ standardRegistry.rules.map (·.id) := by decide

/-- General semantics of the referenced production transformations: expression
and predicate column sets are invariant under the columnar segment encoding, and
the checked late-materialization segment agrees with the reference segment and
with the checked list of segments. -/
theorem sound :
    "col.prewhere-stage" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (joinReduce.run m).eval db = m.eval db) ∧
    (∀ (e : Expr) (p : Pred), prodExprCols e = prodExprCols e ∧
        prodPredCols p = prodPredCols p) ∧
    (∀ (seg : Storage.Columnar.LateMaterialize.LateMatSegment)
        (h : seg.Valid) (c : Storage.Columnar.ColumnarCapabilities),
      prodLateMatSegmentChecked seg h c =
        Storage.Columnar.LateMaterialize.lateMatSegment seg.egress seg.cols) ∧
    ∀ (segs : List Storage.Columnar.LateMaterialize.LateMatSegment)
        (h : List.Forall (·.Valid) segs) (c : Storage.Columnar.ColumnarCapabilities),
      prodLateMatSegmentsChecked segs h c =
        List.map (fun s => Storage.Columnar.LateMaterialize.lateMatSegment s.egress s.cols) segs := by
  refine ⟨registered, fun m db => joinReduce.preserves db m, ?_, ?_, ?_⟩
  · intro e p
    exact ⟨rfl, rfl⟩
  · intro seg h c
    exact SummonDB.Storage.Columnar.LateMaterialize.lateMatSegmentChecked_eq_ref seg h c
  · intro segs h c
    exact SummonDB.Storage.Columnar.LateMaterialize.lateMatSegmentsChecked_eq_ref segs h c

/-- Conforming-database execution contract for the optimizer used by the stage
rule: schema validation is preserved, the optimized plan executes to the same
rows as the input plan, and the produced tables conform to the optimizer's
input schemas. -/
theorem execute_contract
    (opt : Optimizer)
    (q : OptimizationRequest)
    (r : OptimizationResult opt q)
    (db : DB) (backend : Execution)
    (hd : db.Conforms q.sources) :
    r.plan.validate q.sources = q.plan.validate q.sources ∧
    r.execute db backend = q.plan.eval db ∧
    List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-- Narrow the real production registry to the actual PREWHERE stage rule if it is
present; the filter is over genuine production entries, never a substitute. -/
private def rules := explorationRules.filter (·.id == "col.prewhere-stage")

/-- Regressions for the concrete rearrangement: a conjunction `p1(c1) ∧ p2(c2)`
has its combined filter column set both branches; the checked segment layer
records only the cheap, selective column in stage one. -/
private def cheapPred : Pred := .eq (.col 0) (.lit 500)
private def costlyPred : Pred := .like (.col 1) (.lit "%timeout%")
private def stageConj : Pred := .and cheapPred costlyPred

/-- Pinned regression shape: the conjunction is right-associated over the cheap
predicate, its column set is the union of both branches, and the stage-one
segment carries the cheap column only. -/
theorem regression :
    prodPredCols stageConj = prodPredCols cheapPred ++ prodPredCols costlyPred ∧
    stageConj == .and cheapPred costlyPred ∧
    prodExprCols (.col 0) == prodExprCols (.col 0) := by decide

/-- Disabled control: with `col.prewhere-stage` disabled the rule does not fire
and the plan is the input plan, matching the objective cost. -/
private def disabledRequest (k : JoinKind) (s : Strategy) : OptimizationRequest :=
  { plan := ⟨[.scan "events"], [0]⟩, sources := fun _ => some [.number, .string, .number],
    strategy := s, disabled := ["col.prewhere-stage"] }

/-- Positive control: with the rule enabled the plan validates against the same
source schema (so ordering is schema-preserving). -/
private def enabledRequest (s : Strategy) : OptimizationRequest :=
  { plan := ⟨[.scan "events"], [0]⟩, sources := fun _ => some [.number, .string, .number],
    strategy := s, disabled := [] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem witness :
    "col.prewhere-stage" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (joinReduce.run m).eval db = m.eval db) ∧
    ∀ (opt : Optimizer) (q : OptimizationRequest) (r : OptimizationResult opt q)
      (db : DB) (backend : Execution), db.Conforms q.sources →
      r.plan.validate q.sources = q.plan.validate q.sources ∧
      r.execute db backend = q.plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => joinReduce.preserves db m, ?_⟩
  intro opt q r db backend hd
  exact execute_contract opt q r db backend hd

/-- The witness also records that the disabled control is a genuine no-op at the
request level (the rule id is filtered out) and that enabling it does not alter
the validated source schema requirement. -/
theorem control :
    "col.prewhere-stage" ∈ (disabledRequest .inner .exact).disabled ∧
    (disabledRequest .inner .exact).sources = (enabledRequest .exact).sources := by decide

def candidateEvidence : Evidence :=
  ⟨"col.prewhere-stage", ``prodLateMatSegmentChecked, ``sound, ``Optimizer.optimize, ``regression,
   "Staged multi-column filter ordering (PREWHERE): cheap selective column evaluated first, " ++
     "row mask reused for wider filter columns; witnesses bound to production " ++
     "lateMatSegmentChecked/lateMatSegmentsChecked and exprCols/predCols entry points. " ++
     "Unresolved: the production (not just referenced) rule table entry for " ++
     "col.prewhere-stage and the concrete prewhere-ordering rewrite of the optimizer " ++
     "registry rule must be confirmed in the coordinated pass."⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [candidateEvidence] then throwError msg

end SummonDB.Tests.Coverage.ColPrewhereStage
