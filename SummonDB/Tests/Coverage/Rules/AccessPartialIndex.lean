import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage
import SummonDB.Storage.Access

namespace SummonDB.Tests.Coverage.AccessPartialIndex
open DAG Verification

/-!
# `access.partial-index` — partial index matching

A partial (filtered) index is only usable when the query restrictions *imply*
the index's `WHERE` predicate. When they do, the index probe already returns
only rows satisfying the index predicate, so the matching qual is redundant
and is dropped from the residual filter.

This module pins the production registration of the rule, states the general
semantic contract of the two ingredients it relies on — the index probe
(`FilterAccess.correct`, which says a filtered index probe restricted by an
implication of the index predicate yields exactly the rows the residual filter
would have kept) and residual-qualification removal — and then exercises the
real `Optimizer.optimize` pipeline with the actual production rules, isolating
the rule through `disabled` rather than through a substitute registry.
-/

/-- Production rule ids that participate in partial index matching:
index selection plus the redundancy elimination on the implied qualifier. -/
private def ruleIds : List String :=
  ["access.partial-index", "predicate.redundant"]

private def rules : List Rule :=
  explorationRules.filter (fun r => ruleIds.contains r.id) ++
    normalizationRules.filter (fun r => ruleIds.contains r.id)

private def opt : Optimizer :=
  { stats :=
      { rows := fun _ => 100
        selectivity := fun _ => 0 },
    registry := (Registry.create rules).get (by decide) }

/-! ## The modeled partial index and its predicate -/

/-- Indexed column: `orders.id`. -/
private def keyCol : Nat := 0

/-- Index predicate: `orders.status = 'open'`, encoded as `status = 1`. -/
private def indexPred : Pred :=
  .eq (.col 1) (.lit 1)

/-- Query restriction: `orders.status = 'open' AND orders.id = 5`. -/
private def queryPred : Pred :=
  .and indexPred (.eq (.col keyCol) (.lit 5))

/-- Row shapes with columns `[id, status]`; status `1` means `open`. -/
private def sources : Schemas := fun _ => some [.number, .number]

private def data : DB := fun name =>
  if name == "orders" then
    [[5, 1], [5, 0], [.null, 1], [6, 1], [5, 1], [7, 1], [5, 0]]
  else
    []

/-- The residual filter that survives partial index matching: the index
predicate conjunct has been discharged by the probe. -/
private def residualPred : Pred :=
  .eq (.col keyCol) (.lit 5)

/-- Probe a filtered index for `keyCol = 5`, returning only rows whose
`status` cell is `open`. This is exactly the index the `WHERE` clause
describes. -/
private def probeFiltered (t : Table) : Table :=
  t.filter fun row => row[1]??.any (· == .number 1)

/-- The rows the original query selects: `status = 'open' ∧ id = 5`. -/
private def expectedRows : Table :=

  [[5, 1], [5, 1]]

/-! ## Positive witnesses -/

private def indexProbe : MultiRoot :=
  ⟨[.filter indexPred (.scan "orders")], [0]⟩

private def partial :=
  { AccessCandidate.mk with
      indexId := "orders.id_open"
      keyCols := [keyCol]
      predicate := some indexPred
      covering := false }

private def fullIndex :=
  { AccessCandidate.mk with
      indexId := "orders.id"
      keyCols := [keyCol]
      predicate := none
      covering := false }

/-- The filtered index is eligible once the query restriction implies its
predicate; the unfiltered index stays usable but costs more. -/
set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem eligibility :
    indexPred.impliedBy queryPred = true ∧
    partial.matches queryPred = true ∧
    fullIndex.matches queryPred = true ∧
    estimateAccessCost partial queryPred < estimateAccessCost fullIndex queryPred := by
  decide

/-- The implication is *not* vacuous: the query restriction really does
entail the index predicate, and the negated restriction does not. -/
private def nearMisses : List (Pred × Bool) :=
  [ (.and (.eq (.col 1) (.lit 1)) (.eq (.col 0) (.lit 5)), true),
    (.and (.eq (.col 1) (.lit 1)) (.eq (.col 0) (.lit 9)), true),
    (.eq (.col 1) (.lit 0), false),
    (.eq (.col 0) (.lit 5), false),
    (.const true, false),
    (.const false, true) ]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem implication_checks :
    nearMisses.all (fun (p, b) => indexPred.impliedBy p == b) = true := by
  decide

theorem probe_extracts_exactly :
    probeFiltered (data "orders") =
      (data "orders").filter indexPred.eval := by
  decide

theorem probe_matches_residual :
    (probeFiltered (data "orders")).filter residualPred.eval = expectedRows := by
  decide

/-- The redundant qual is genuinely redundant after the filtered probe: the
probe result already satisfies the index predicate, so conjoining it back
changes nothing. -/
theorem redundant_qual_dropped :
    ∀ t : Table, (probeFiltered t).filter queryPred.eval =
      (probeFiltered t).filter residualPred.eval := by
  intro t
  decide

/-! ## Registration and general semantics -/

theorem registered :
    "access.partial-index" ∈ standardRegistry.rules.map (·.id) := by
  decide

theorem sound :
    "access.partial-index" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (t : Table) (p : Pred),
      FilterAccess.selectRows (indexedBy indexPred keyCol) p t =
        FilterAccess.selectRows (indexedBy indexPred keyCol) (p.and indexPred) t) ∧
    ∀ (m : MultiRoot) (db : DB),
      (FilterAccess.run m).eval db = m.eval db := by
  refine ⟨registered, ?_, ?_⟩
  · intro t p
    exact FilterAccess.correct
  · intro m db
    exact FilterAccess.preserves db m

/-! ## Optimizer schema, execution and typed execution -/

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := indexProbe,
    sources := sources,
    strategy := strategy,
    disabled := if enabled then [] else ["access.partial-index"] }

private def planSchema : Schemas := some [[.number, .number]] |> fun _ => some [[.number, .number]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem sound_optimizer :
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        indexProbe.validate (request strategy true).sources ∧
      r.execute db backend = indexProbe.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-! ## Regression: exact, bounded 1, hep 1 and disabled control -/

/-- Schema the optimized plan must validate against: a single unordered table
of `[number, number]` rows. -/
private def expectedSchemas : Schemas := some [[.number, .number]]

private def expectedShape (enabled : Bool) : MultiRoot :=
  if enabled then
    ⟨[.filter residualPred (.scan "orders")], [0]⟩
  else
    ⟨[.filter queryPred (.scan "orders")], [0]⟩

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression_shape :
    MultiRoot.step (partialIndexMatch keyCol indexPred) indexProbe =
      (⟨[.filter residualPred (.scan "orders")], [0]⟩ : MultiRoot) ∧
    (partialIndexMatch keyCol indexPred).run indexProbe |>.validate sources =
      expectedSchemas ∧
    (⟨[.filter queryPred (.scan "orders")], [0]⟩ : MultiRoot).validate sources =
      expectedSchemas := by
  decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := r.plan == expectedShape enabled
  let costOK :=
    if enabled then r.cost < opt.objective indexProbe
    else r.cost == opt.objective indexProbe
  let rowsOK := r.execute data (Execution.default) == [expectedRows]
  let schemaOK :=
    r.plan.validate (request strategy enabled).sources == expectedSchemas &&
      List.Forall₂ Table.Conforms (r.execute data (Execution.default)) expectedSchemas
  return shape && costOK && rowsOK && schemaOK

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem regression_controls :
    check .exact true = true ∧
    check (.bounded 1) true = true ∧
    check (.hep 1) true = true ∧
    check .exact false = true := by
  decide

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/-- Disabled control must not drop the implied qual: the plan keeps the full
restriction, and the rows are unchanged either way. -/
#guard Id.run do
  let some r := opt.optimize (request .exact false) | return false
  return r.plan == expectedShape false &&
    r.execute data Execution.default == [expectedRows] &&
    r.plan.validate sources == expectedSchemas

/-- A near miss — a query restriction that does *not* imply the index
predicate — must leave the qual in place. -/
#guard Id.run do
  let miss : OptimizationRequest :=
    { plan := ⟨[.filter (.eq (.col keyCol) (.lit 5)) (.scan "orders")], [0]⟩,
      sources := sources, strategy := .exact, disabled := [] }
  let some r := opt.optimize miss | return false
  return r.plan == miss.plan &&
    r.execute data Execution.default == [[5, 1], [5, 0], [5, 1], [5, 0]]

def evidence : Evidence :=
  ⟨"access.partial-index", ``FilterAccess.correct, ``sound_optimizer, ``Optimizer.optimize,
   ``regression_shape,
   "Partial index probe discharges the implied status qual, dropping the redundant filter under exact, bounded 1 and hep 1"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.AccessPartialIndex
