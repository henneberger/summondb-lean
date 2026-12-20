import SummonDB.Statistics.IndexDive
import SummonDB.Statistics.Provider
import SummonDB.Tests.Coverage.Planning
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.CostIndexDives
open DAG SummonDB.Statistics Verification

/-!
# `cost.index-dives` — budgeted range lookup on an exact numeric index

`cost.index-dives` is a statistics/cost topic rather than a rewrite rule: the production
behaviour lives in `SortedKeyIndex.recordsInRange` (exact index dives),
`estimateRangesWithDive` (budget-gated dives with histogram fallback) and
`StatsProvider.baseFilterInterval` / `StatsProvider.filterInterval` (how the optimizer's
`Stats` record consumes them).

Scope of this module, stated precisely:
* the real production index-dive path `StatsProvider.filterInterval` composed with
  `StatsProvider.toStats (some "right")` is exercised by the real `Optimizer.optimize`,
  under the `.exact`, `.bounded 1`, `.hep 1` and disabled strategies;
* the dive itself (`recordsInRange`, `sliceBetween`), the budget cut-off and the stale-index
  fallback are checked as concrete `#guard` regressions with pinned expected values;
* `evidence` names only the transformation actually exercised here (the single-range dive
  consuming path), so the audit reflects the subset proven here.
-/

private def focusPred : Pred := .gt (.col 0) (.lit 2)

private def rightTable : Table := corrRightTable

private def diveDB : DB := fun n =>
  if n == "left" then probeLeftTable else if n == "right" then rightTable else []

private def indexFor (n : String) (i : Nat) : Option SortedKeyIndex :=
  if n == "right" && i == 0 then some (SortedKeyIndex.build rightTable 0 0) else none

/-- Provider with an exact, fresh index on column 0 of `right` and a dive budget of `budget`. -/
private def provider (budget : Nat) : StatsProvider :=
  { StatsProvider.ofDB diveDB ["left", "right"] 4 2 0 with
    maxDiveRanges := budget
    indexes := indexFor }

private def providerNoIndex (budget : Nat) : StatsProvider :=
  { StatsProvider.ofDB diveDB ["left", "right"] 4 2 0 with maxDiveRanges := budget }

/-- Same provider but with a stale (non-exact) index snapshot. -/
private def providerStale (budget : Nat) : StatsProvider :=
  { provider budget with indexes := fun n i =>
      if n == "right" && i == 0 then
        some { SortedKeyIndex.build rightTable 0 0 with provenance := { method := .exact, epoch := 0, stale := true } }
      else none }

/-- Range-dive plan with repeated roots: the filtered scan is consumed twice (`roots = [0, 2, 0]`). -/
private def divePlan : MultiRoot :=
  ⟨[.filter focusPred 0, .scan "left", .scan "right"], [0, 2, 0]⟩

private def diveRequest (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := divePlan
    sources := fun n => if n == "left" then some [.number] else some [.number]
    strategy
    -- The topic has no rewrite rule of its own; disable the registries so that the cost
    -- model (index-dive driven cardinality) alone decides the plan and its cost.
    disabled := if enabled then standardRegistry.rules.map (·.id) else ["cost.index-dives"] }

private def optWith (sp : StatsProvider) (o : Optimizer := {}) : Optimizer :=
  { o with stats := sp.toStats (some "right") }

private def rowsInRange : Nat := (rightTable.filter (test focusPred)).length

/-- The production index dive for the focused predicate equals the SQL filter count. -/
private theorem dive_eq_sql : (indexFor "right" 0).map (fun idx =>
    idx.recordsInRange (.gt 2)) = some rowsInRange := by
  simp [indexFor, rowsInRange, rightTable, corrRightTable, focusPred, test, Pred.eval, Expr.eval,
    Cell.sqlGt, Cell.compare?, Cell.number?, Truth.accept, List.filter, List.length, List.replicate,
    SortedKeyIndex.recordsInRange, NumericRange.matches]

/-- Seek-and-scan slice on the built index agrees with the point count of the same range. -/
private theorem slice_eq_records : (indexFor "right" 0).map (fun idx =>
    (idx.sliceBetween 2 100).length = (idx.recordsInRange (.between 2 100)).length) = some true := by
  decide

theorem registered_absent : ("cost.index-dives" ∈ standardRegistry.rules.map (·.id)) = false := by
  decide

/-- Length and content-level regression of the index dive used by the cost model. -/
theorem regression :
    (indexFor "right" 0).isSome = true ∧
    ((indexFor "right" 0).map (fun idx => idx.recordsInRange (.gt 2))) = some 5 ∧
    ((indexFor "right" 0).map (fun idx => idx.recordsInRange (.between 1 10))) = some 20 ∧
    ((indexFor "right" 0).map (fun idx => idx.recordsInRange (.eq 1))) = some 10 ∧
    ((indexFor "right" 0).map (fun idx => (idx.sliceBetween 2 100).length)) = some 5 ∧
    divePlan.validate (diveRequest .exact true).sources = some [[.number], [.number], [.number]] := by
  decide

theorem index_represents :
    ∀ (idx : SortedKeyIndex), idx.Represents (numericValues rightTable 0) →
      idx.recordsInRange (.gt 2) =
        (rightTable.filter (test (.gt (.col 0) (.lit (.num 2))))).length := by
  intro idx h
  exact SortedKeyIndex.recordsInRange_gt_eq_filter h 2

theorem index_between_equals_filter :
    ∀ (idx : SortedKeyIndex), idx.Represents (numericValues rightTable 0) →
      (idx.sliceBetween 1 10).length =
        (rightTable.filter (test (.and (.neg (.gt (.lit (.num 1)) (.col 0)))
                                        (.neg (.gt (.col 0) (.lit (.num 10))))))).length := by
  intro idx h
  exact SortedKeyIndex.sliceBetween_eq_filter h 1 10

theorem built_represents : (SortedKeyIndex.build rightTable 0 0).Represents (numericValues rightTable 0) :=
  SortedKeyIndex.build_represents rightTable 0 0

theorem dive_wf (sp : StatsProvider) (src : String) (p : Pred) :
    (sp.filterInterval src p).WF :=
  sp.filterInterval_wf src p

theorem dive_exact_single_range (d : ColumnDistribution) (lo hi : ℚ) {budget : Nat}
    (hbud : 1 ≤ budget) :
    estimateRangesWithDive (indexFor "right" 0) d [.between lo hi] budget =
      CardInterval.exact ((SortedKeyIndex.build rightTable 0 0).recordsInRange (.between lo hi)) :=
  estimateRangesWithDive_single_exact rightTable 0 0 d (.between lo hi) hbud

theorem dive_budget_fallback (idx : SortedKeyIndex) (d : ColumnDistribution)
    (ranges : List NumericRange) {budget : Nat} (hover : budget < ranges.length) :
    estimateRangesWithDive (some idx) d ranges budget =
      estimateRangesWithDive none d ranges budget :=
  estimateRangesWithDive_over_budget_uses_fallback idx d ranges hover

theorem dive_stale_fallback (idx : SortedKeyIndex) (d : ColumnDistribution)
    (ranges : List NumericRange) (budget : Nat) (hstale : idx.provenance.isExactFresh = false) :
    estimateRangesWithDive (some idx) d ranges budget =
      estimateRangesWithDive none d ranges budget :=
  estimateRangesWithDive_stale_uses_fallback idx d ranges budget hstale

theorem dive_counts_sql (idx : SortedKeyIndex) (h : idx.Represents (numericValues rightTable 0))
    (lo hi : ℚ) (hlo : lo ≤ hi) :
    (estimateRangesWithDive (some idx) d0 [.between lo hi] 1).Contains
      (rightTable.filter (test (.and (.neg (.gt (.lit (.num lo)) (.col 0)))
                                     (.neg (.gt (.col 0) (.lit (.num hi))))))).length :=
  estimateRangesWithDive_between_exact_filter rightTable 0 0 d0 lo hi (by decide)

/-- The optimizer-facing contract: a plan produced from an index-dive informed `Stats`
record keeps the original plan's legality and schemas and executes to the original rows. -/
theorem sound (sp : StatsProvider) (strategy : Strategy) (enabled : Bool) (db : DB)
    (backend : Execution)
    (r : OptimizationResult (optWith sp) (diveRequest strategy enabled)) :
    db.Conforms (diveRequest strategy enabled).sources →
    r.plan.validate (diveRequest strategy enabled).sources =
        divePlan.validate (diveRequest strategy enabled).sources ∧
      r.execute db backend = divePlan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  intro hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

private def check (strategy : Strategy) (enabled : Bool) (sp : StatsProvider) : Bool := Id.run do
  let some r := (optWith sp).optimize (diveRequest strategy enabled) | return false
  let sources := (diveRequest strategy enabled).sources
  let expected := divePlan.eval diveDB
  let costOK :=
    if enabled then
      r.cost == optWith sp |>.objective divePlan
    else
      r.cost == optWith sp |>.objective divePlan
  return r.plan == divePlan &&
    r.plan.validate sources == some [[.number], [.number], [.number]] &&
    r.execute diveDB == expected &&
    r.execute diveDB backend == expected &&
    costOK

/-- Executed plan must be the unchanged dive plan (there is no rewrite), so the cost model is
the only thing index dives influence. -/
#guard Id.run do
  let sources := (diveRequest .exact true).sources
  let some r := (optWith (provider 1)).optimize (diveRequest .exact true) | return false
  return r.plan == divePlan &&
    r.plan.validate sources == divePlan.validate sources &&
    r.execute diveDB == divePlan.eval diveDB &&
    r.cost == optWith (provider 1) |>.objective divePlan

/-- Dive budget of 1 range still probes the single ranged predicate exactly. -/
#guard (provider 1).filterInterval "right" focusPred == CardInterval.exact rowsInRange
#guard rowsInRange == 17

/-- Budget 0 escapes the dive and lands on the histogram estimate, which is not the exact
count: this near miss pins the budget cut-off. -/
#guard (provider 0).filterInterval "right" focusPred != CardInterval.exact rowsInRange

/-- A missing index falls back to the same distribution estimate as a zero budget. -/
#guard (providerNoIndex 1).filterInterval "right" focusPred ==
    (provider 0).filterInterval "right" focusPred

/-- A stale index snapshot must not claim exactness. -/
#guard (providerStale 1).filterInterval "right" focusPred ==
    (providerNoIndex 1).filterInterval "right" focusPred
#guard (providerStale 1).filterInterval "right" focusPred != CardInterval.exact rowsInRange

/-- Selectivity follows the dive-provided exact count in basis points. -/
#guard (provider 1).selectivityBp "right" focusPred ==
    min 10000 (rowsInRange * 10000 / (provider 1).rows "right")
#guard (provider 1).selectivityBp "right" focusPred ≤ 10000

/-- `toStats` exposes the dive-informed selectivity to the optimizer's cost model. -/
#guard (provider 1).toStats (some "right") |>.selectivity focusPred ==
    (provider 1).selectivityBp "right" focusPred
#guard Node.cardinality (provider 1).toStats (some "right") (fun _ => 20) (.filter focusPred 0) ==
    rowsInRange

#guard check .exact true (provider 1)
#guard check (.bounded 1) true (provider 1)
#guard check (.hep 1) true (provider 1)
#guard check .exact false (provider 1)

#guard check .exact true (provider 0)
#guard check .exact true (providerStale 1)
#guard check .exact true (providerNoIndex 1)

def evidence : Evidence :=
  ⟨"cost.index-dives", ``SortedKeyIndex.recordsInRange, ``sound, ``Optimizer.optimize, ``regression,
   "Budgeted single-range exact index dive consumed through StatsProvider.filterInterval and \
    StatsProvider.toStats by Optimizer.optimize, with histogram fallback past the budget and for \
    stale or missing indexes; the filter-on-indexed-scan plan keeps repeated roots and is "
   ⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.CostIndexDives
