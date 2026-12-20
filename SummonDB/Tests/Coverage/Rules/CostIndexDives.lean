import SummonDB.Statistics.IndexDive
import SummonDB.Statistics.Provider
import SummonDB.Tests.Statistics.Planning
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.CostIndexDives
open DAG SummonDB.Statistics Verification SummonDB.Tests.Statistics.Planning

/-!
# `cost.index-dives` — budgeted index dives on an exact numeric index

-- GAP: `cost.index-dives` is a statistics/cost topic, not a rewrite rule: no production rule
-- is registered under this ID (`"cost.index-dives" ∉ standardRegistry.rules`), so there is no
-- optimizer-visible transformation to audit and no `Evidence` entry is claimed here. The
-- production behaviour lives in `SortedKeyIndex.recordsInRange` / `SortedKeyIndex.sliceBetween`
-- (exact index dives), `estimateRangesWithDive` (budget-gated dives with histogram fallback)
-- and `StatsProvider.baseFilterInterval`, whose results reach the optimizer's `Stats` record
-- through `StatsProvider.selectivityBp` / `StatsProvider.toStats`.
-/

private def rightTable : Table := corrRightTable

/-- Two-column snapshot: `left` = 30 probe rows with duplicates and NULLs, `right` = 20 rows
with `col 0 ∈ {1×10, 2×5, 3×5}` and `col 1 = 10 * col 0`. -/
private def diveDB : DB := fun n =>
  if n == "left" then probeLeftTable
  else if n == "right" then rightTable
  else []

private def indexFor (n : String) (i : Nat) : Option SortedKeyIndex :=
  if n == "right" && i == 0 then some (SortedKeyIndex.build rightTable 0 0) else none

/-- `right` profile (4 buckets, MCV limit 2, epoch 0) plus a fresh index on column 0 and the
given range budget. -/
private def provider (budget : Nat) : StatsProvider :=
  { StatsProvider.ofDB diveDB ["left", "right"] 4 2 0 with
    maxDiveRanges := budget
    indexes := indexFor }

private def providerNoIndex (budget : Nat) : StatsProvider :=
  { StatsProvider.ofDB diveDB ["left", "right"] 4 2 0 with maxDiveRanges := budget }

/-- Same index, but the snapshot is marked stale so it must never claim exactness. -/
private def staleRightIndex : SortedKeyIndex :=
  { SortedKeyIndex.build rightTable 0 0 with
      provenance := { method := .exact, epoch := 0, stale := true } }

private def providerStale (budget : Nat) : StatsProvider :=
  { provider budget with indexes := fun n i =>
      if n == "right" && i == 0 then some staleRightIndex else none }

/-- Ranged predicate over column 0 of `right`; `standardRangeSupport` derives a numeric range. -/
private def rangePred : Pred := .gt (.col 0) (.lit (.num 2))

private def dist := collectColumnDistribution rightTable 0 4 2 0

/-! ## The dive primitive -/

theorem registered_absent : ("cost.index-dives" ∈ standardRegistry.rules.map (·.id)) = false := by
  native_decide

/-- A built index is a sorted permutation of the numeric values of the indexed column. -/
theorem built_represents :
    (SortedKeyIndex.build rightTable 0 0).Represents (numericValues rightTable 0) :=
  SortedKeyIndex.build_represents rightTable 0 0

/-- The B-tree seek-and-scan slice has the same length as the `recordsInRange` dive. -/
theorem slice_agrees :
    ((SortedKeyIndex.build rightTable 0 0).sliceBetween 1 2).length =
      (SortedKeyIndex.build rightTable 0 0).recordsInRange (.between 1 2) :=
  SortedKeyIndex.sliceBetween_length_eq (SortedKeyIndex.build_represents rightTable 0 0).1 1 2

/-- Dive counts equal the SQL filter counts of the same range predicates on the same table. -/
theorem dive_counts_sql :
    (SortedKeyIndex.build rightTable 0 0).recordsInRange (.gt 2) =
        (rightTable.filter (test (.gt (.col 0) (.lit (.num 2))))).length ∧
    (SortedKeyIndex.build rightTable 0 0).recordsInRange (.eq 2) =
        (rightTable.filter (test (.eq (.col 0) (.lit (.num 2))))).length ∧
    (SortedKeyIndex.build rightTable 0 0).recordsInRange (.between 1 2) =
        (rightTable.filter (test (.and (.neg (.gt (.lit (.num 1)) (.col 0)))
                                       (.neg (.gt (.col 0) (.lit (.num 2))))))).length :=
  ⟨SortedKeyIndex.recordsInRange_gt_eq_filter built_represents 2,
   SortedKeyIndex.recordsInRange_eq_eq_filter built_represents 2,
   SortedKeyIndex.recordsInRange_between_eq_filter built_represents 1 2⟩

/-- Pinned explicit expectations: 10 keys equal 1, 5 equal 2, 5 equal 3; the non-numeric
column 1 contributes nothing; NULLs and out-of-range boundaries contribute nothing. -/
theorem regression :
    ((indexFor "right" 0).map (fun idx => idx.recordsInRange (.gt 2))) = some 5 ∧
    ((indexFor "right" 0).map (fun idx => idx.recordsInRange (.eq 1))) = some 10 ∧
    ((indexFor "right" 0).map (fun idx => idx.recordsInRange (.between 1 2))) = some 15 ∧
    ((indexFor "right" 0).map (fun idx => (idx.sliceBetween 2 10).length)) = some 10 ∧
    ((indexFor "right" 0).map (fun idx => idx.recordsInRange (.between 3 1))) = some 0 ∧
    ((indexFor "right" 0).map (fun idx => idx.recordsInRange (.lt 1))) = some 0 ∧
    ((indexFor "right" 0).map (fun idx => idx.recordsInRange (.gt 3))) = some 0 ∧
    ((indexFor "right" 0).map (fun idx => idx.recordsInRange (.eq 99))) = some 0 ∧
    ((indexFor "right" 1).map (fun idx => idx.recordsInRange (.gt 2))) = none ∧
    rightTable.length = 20 := by
  native_decide

/-- Within budget the dive is exact; past the budget or on a stale index the estimate is the
plain histogram estimate instead. -/
theorem budget_gating :
    estimateRangesWithDive (indexFor "right" 0) dist [.eq 1] 1 = CardInterval.exact 10 ∧
    estimateRangesWithDive (indexFor "right" 0) dist [.gt 2, .lt 2] 1 =
      estimateRangesWithDive none dist [.gt 2, .lt 2] 1 ∧
    estimateRangesWithDive ((providerStale 1).indexes "right" 0) dist [.eq 1] 1 =
      estimateRangesWithDive none dist [.eq 1] 1 :=
  ⟨(estimateRangesWithDive_single_exact rightTable 0 0 dist (.eq 1) (Nat.le_refl 1)).trans (by native_decide),
   estimateRangesWithDive_over_budget_uses_fallback _ dist [.gt 2, .lt 2] (by decide),
   estimateRangesWithDive_stale_uses_fallback staleRightIndex dist [.eq 1] 1 (by decide)⟩

/-- Every filter interval the provider reports is well-formed, and the dive-driven selectivity
stays inside `0..10000` basis points. -/
theorem provider_wf (sp : StatsProvider) (src : String) (p : Pred) :
    (sp.filterInterval src p).WF ∧ sp.selectivityBp src p ≤ 10000 :=
  ⟨sp.filterInterval_wf src p, sp.selectivityBp_le src p⟩

/-! ## What the dive feeds into the cost model -/

#guard rightTable.length == 20

/-- The dive-driven selectivity in basis points, and the cardinality the optimizer's
`Stats` record derives for a filter on `right`. -/
theorem selectivity_from_dive :
    (provider 1).selectivityBp "right" rangePred =
        (min 10000 (5 * 10000 / (provider 1).rows "right")) ∧
    Node.cardinality ((provider 1).toStats (some "right")) (fun _ => 20)
        (.filter rangePred 0) = 5 :=
  ⟨by native_decide, by native_decide⟩

#guard (provider 1).filterInterval "right" rangePred == CardInterval.exact 5
#guard (diveDB "right").length == 20
#guard ((provider 1).indexes "right" 0).map (fun idx => idx.recordsInRange (.gt 2)) == some 5

-- Budget exhausted: the estimate is no longer the exact dive count.
#guard (provider 0).filterInterval "right" rangePred != CardInterval.exact 5

-- A stale index never claims exactness, even with budget left.
#guard (providerStale 1).filterInterval "right" rangePred != CardInterval.exact 5
-- providerStale falls back to non-exact interval (checked above)

-- A column with no index at all also falls back to the histogram estimate.
#guard (providerNoIndex 1).filterInterval "right" (.gt (.col 1) (.lit (.num 100))) !=
    CardInterval.exact 5
#guard (provider 1).filterInterval "right" (.gt (.col 1) (.lit (.num 100))) ==
    (providerNoIndex 1).filterInterval "right" (.gt (.col 1) (.lit (.num 100)))

/-! ## Optimizer still executes the original plan (no rewrite rule fires) -/

private def divePlan : MultiRoot :=
  ⟨[.filter rangePred 1, .scan "left", .scan "right"], [0, 1, 2]⟩

private def diveSources : Schemas := fun n =>
  if n == "left" then some [.number] else some [.number, .number]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := divePlan
    sources := diveSources
    strategy
    disabled := if enabled then standardRegistry.rules.map (·.id) else [] }

private def optWith (sp : StatsProvider) : Optimizer :=
  { stats := sp.toStats (some "right") }

theorem plans_preserved :
    ∀ (strategy : Strategy) (db : DB)
      (r : OptimizationResult (optWith (provider 1)) (request strategy true)),
      r.plan.eval db = divePlan.eval db := by
  intro strategy db r
  exact r.sound db

private def runPhysical {o : Optimizer} {q : OptimizationRequest}
    (r : OptimizationResult o q) (db : DB) : List Table :=
  let cache := tabulateAt (fun i => Physical.runNode r.policy i db) r.plan.graph 0
  r.plan.roots.map (read cache)

private def check (strategy : Strategy) (enabled : Bool) (sp : StatsProvider) : Bool := Id.run do
  let sources := (request strategy enabled).sources
  let some r := (optWith sp).optimize (request strategy enabled) | return false
  return r.plan.validate sources == some [[.number, .number], [.number], [.number, .number]] &&
    runPhysical r diveDB == divePlan.eval diveDB

#guard check .exact true (provider 1)
#guard check (.bounded 1) true (provider 1)
#guard check (.hep 1) true (provider 1)
#guard check .exact false (provider 0)

end SummonDB.Tests.Coverage.CostIndexDives
