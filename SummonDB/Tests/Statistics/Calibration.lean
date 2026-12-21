import SummonDB.Statistics.Provider
import SummonDB.DAG.MultiRoot

namespace SummonDB.Tests.Statistics.Calibration
open SummonDB.Statistics SummonDB.DAG

/-!
# Comprehensive Acceptance, Measurement, and Adversarial Guard Suite for Wave 03 Statistics

Covers all 6 assigned catalog IDs:
- `cost.histograms` (uniform vs skewed equal-row tables, MCV + non-MCV, histograms, all-NULL, empty, sampling)
- `cost.extended-stats` (composite keys, FD degree, conditional selectivity, correlation vs independence, GROUP BY)
- `cost.feedback` (source-keyed feedback, epoch invalidation, repeated-source isolation, interval reconciliation)
- `cost.index-dives` (sorted B-tree seek-and-scan slice exactness, budget-gated histogram fallback)
- `cost.secondary-stats` (active/fresh guards, NDV clamping, operator cardinality hooks, fallback)
- `cost.support-functions` (clamped selectivity hooks, range derivation, table-function row hooks)
Plus projected alias and selective predicate NULL/NDV propagation.
-/

/-! ## Fixtures -/

/-- 20-row uniform table: values `1..10`, 2 rows each. -/
private def uniformTable : Table :=
  [[1, 10], [1, 20], [2, 10], [2, 20], [3, 10], [3, 20], [4, 10], [4, 20], [5, 10], [5, 20],
   [6, 10], [6, 20], [7, 10], [7, 20], [8, 10], [8, 20], [9, 10], [9, 20], [10, 10], [10, 20]]

/-- 20-row skewed table (equal row count to `uniformTable`): value `1` appears 15 times,
values `2..6` appear once each. -/
private def skewedTable : Table :=
  (List.replicate 15 [Cell.num 1, Cell.num 100]) ++
  [[2, 200], [3, 300], [4, 400], [5, 500], [6, 600]]

/-- 10-row all-NULL table. -/
private def allNullTable : Table :=
  List.replicate 10 [Cell.null, Cell.null]

/-- Empty table. -/
private def emptyTable : Table := []

/-- 20-row correlated table with exact FD `c0 → c1`: `(1,10)×10, (2,20)×6, (3,30)×4`. -/
private def corrTable : Table :=
  (List.replicate 10 [Cell.num 1, Cell.num 10]) ++
  (List.replicate 6 [Cell.num 2, Cell.num 20]) ++
  (List.replicate 4 [Cell.num 3, Cell.num 30])

/-- Correlated table with NULL tuples for GROUP BY testing. -/
private def corrWithNulls : Table :=
  corrTable ++ [[.null, 10], [.null, 10], [1, .null]]

/-- Mixed NULL/non-NULL table for alias & predicate propagation. -/
private def mixedTable : Table :=
  [[1, 100], [1, .null], [2, 200], [.null, 200], [.null, .null], [3, 300]]

/-! ## 1. Uniform vs Skewed Equal-Row Tables (`cost.histograms`) -/

private def dUniform := collectColumnDistribution uniformTable 0 4 2 0
private def dSkewed := collectColumnDistribution skewedTable 0 4 1 0

#guard uniformTable.length == 20 && skewedTable.length == 20
#guard dUniform.consistent && dSkewed.consistent
#guard dUniform.ndv == 10 && dUniform.maxFreq == 2 && dUniform.skewFactorBp == 10000
#guard dSkewed.ndv == 6 && dSkewed.maxFreq == 15 && dSkewed.skewFactorBp > dUniform.skewFactorBp

-- Actual vs uniform-NDV vs MCV predictions on hot key `1` and cold key `2`
private def actUnifEq1 := (uniformTable.filter (test (.eq (.col 0) (.lit 1)))).length
private def actSkewEq1 := (skewedTable.filter (test (.eq (.col 0) (.lit 1)))).length
private def actSkewEq2 := (skewedTable.filter (test (.eq (.col 0) (.lit 2)))).length

#guard actUnifEq1 == 2 && uniformEqEstimate dUniform 1 == 2 && mcvEqEstimate dUniform 1 == 2
#guard absError actUnifEq1 (uniformEqEstimate dUniform 1) == 0
#guard absError actUnifEq1 (mcvEqEstimate dUniform 1) == 0

-- On skewed hot key `1`: uniform-NDV error = 12 (3 vs 15), MCV error = 0 (15 vs 15)!
#guard actSkewEq1 == 15 && uniformEqEstimate dSkewed 1 == 3 && mcvEqEstimate dSkewed 1 == 15
#guard absError actSkewEq1 (uniformEqEstimate dSkewed 1) == 12
#guard absError actSkewEq1 (mcvEqEstimate dSkewed 1) == 0

-- On skewed cold key `2` (outside top-1 MCV): remaining mass 5 / remaining NDV 5 = 1 (error = 0!)
#guard actSkewEq2 == 1 && uniformEqEstimate dSkewed 2 == 3 && mcvEqEstimate dSkewed 2 == 1
#guard absError actSkewEq2 (uniformEqEstimate dSkewed 2) == 2
#guard absError actSkewEq2 (mcvEqEstimate dSkewed 2) == 0

-- Range predicate `col > 2` on skewed vs uniform tables: certified intervals contain actual
private def actUnifGt2 := (uniformTable.filter (test (.gt (.col 0) (.lit 2)))).length
private def actSkewGt2 := (skewedTable.filter (test (.gt (.col 0) (.lit 2)))).length
private def ivUnifGt2 := dUniform.filterGtInterval 2
private def ivSkewGt2 := dSkewed.filterGtInterval 2

#guard actUnifGt2 == 16 && ivUnifGt2.lower ≤ actUnifGt2 && actUnifGt2 ≤ ivUnifGt2.upper
#guard actSkewGt2 == 4 && ivSkewGt2.lower ≤ actSkewGt2 && actSkewGt2 ≤ ivSkewGt2.upper
#guard absError actSkewGt2 ivSkewGt2.estimate ≤ ivSkewGt2.upper - ivSkewGt2.lower

-- All-NULL and empty fallbacks
private def dAllNull := collectColumnDistribution allNullTable 0 4 2 0
private def dEmpty := collectColumnDistribution emptyTable 0 4 2 0

#guard dAllNull.consistent && dAllNull.nullCount == 10 && dAllNull.nonNullCount == 0 && dAllNull.ndv == 0
#guard dAllNull.filterIsNullInterval == CardInterval.exact 10
#guard dAllNull.filterEqInterval 1 == CardInterval.exact 0
#guard dAllNull.filterEqInterval .null == CardInterval.exact 0
#guard mcvEqEstimate dAllNull 1 == 0 && uniformEqEstimate dAllNull 1 == 0

#guard dEmpty.consistent && dEmpty.rowCount == 0 && dEmpty.nullCount == 0 && dEmpty.ndv == 0
#guard scaleSampledCount 5 0 1000 == 0
#guard scaleSampledCount 5 10 100 == 50
#guard scaleSampledCount 20 20 20 == 20

/-! ## 2. Projected Alias and Selective Predicate Propagation -/

private def tsMixed := TableSummary.ofTable mixedTable 2 0
private def projExprs : List Expr := [.col 1, .col 0, .lit 42, .lit .null]
private def tsProj := tsMixed.project projExprs
private def projActual := projectTable projExprs mixedTable

#guard (tsProj.col 0) == ColumnSummary.ofTable projActual 0 0
#guard (tsProj.col 1) == ColumnSummary.ofTable projActual 1 0
#guard (tsProj.col 2).nullCount == 0 && (tsProj.col 2).nonNullCount == 6 && (tsProj.col 2).ndv == 1
#guard (tsProj.col 3).nullCount == 6 && (tsProj.col 3).nonNullCount == 0 && (tsProj.col 3).ndv == 0

private def tsAfterIsNull := tsMixed.afterFilter (fun _ => none) 5000 (.isNull (.col 0))
private def tsAfterNotNull := tsMixed.afterFilter (fun _ => none) 5000 (.neg (.isNull (.col 0)))
private def tsAfterEq1 := tsMixed.afterFilter (fun c => some (collectColumnDistribution mixedTable c)) 5000 (.eq (.col 0) (.lit 1))

#guard tsAfterIsNull.rowCount == 2 && (tsAfterIsNull.col 0).nullCount == 2 && (tsAfterIsNull.col 0).ndv == 0
#guard tsAfterNotNull.rowCount == 4 && (tsAfterNotNull.col 0).nullCount == 0 && (tsAfterNotNull.col 0).ndv == 3
#guard tsAfterEq1.rowCount == 2 && (tsAfterEq1.col 0).nullCount == 0 && (tsAfterEq1.col 0).ndv == 1

theorem mixed_proj_col0_exact :
    ColumnSummary.ofTable projActual 0 0 = ColumnSummary.ofTable mixedTable 1 0 :=
  project_col_exact mixedTable projExprs 0 1 0 rfl

theorem mixed_filter_isNotNull_exact :
    let t' := mixedTable.filter (test (.neg (.isNull (.col 0))))
    t'.length = 4 ∧ nullCount t' 0 = 0 ∧ nonNullNDV t' 0 = 3 := by
  have h := filter_isNotNull_columnSummary_exact mixedTable 0
  exact ⟨h.1, h.2.1, h.2.2.2⟩

/-! ## 3. Extended Stats, Correlation, FDs, and GROUP BY (`cost.extended-stats`) -/

private def dCorr0 := collectColumnDistribution corrTable 0 4 4 0
private def dCorr1 := collectColumnDistribution corrTable 1 4 4 0
private def cdCorr := collectCompositeDistribution corrTable [0, 1] 0
private def fdDeg := fdDegreeBp corrTable 0 1

#guard fdDeg == 10000
#guard cdCorr.ndv == 3 && dCorr0.ndv * dCorr1.ndv == 9

-- Correlated positive control: `c0 = 1 ∧ c1 = 10` (actual = 10)
-- Independence underestimates at 5 (error = 5); FD-blended = 10 (error = 0); Composite = 10 (error = 0)!
private def actCorrHit :=
  (corrTable.filter (test (.and (.eq (.col 0) (.lit 1)) (.eq (.col 1) (.lit 10))))).length
private def estIndepHit := independenceConjEqEstimate dCorr0 dCorr1 1 10
private def estFdHit := fdBlendedConjEqEstimate dCorr0 dCorr1 fdDeg 1 10
private def ivCompHit := cdCorr.conjEqInterval 1 10

#guard actCorrHit == 10 && estIndepHit == 5 && estFdHit == 10 && ivCompHit == CardInterval.exact 10
#guard absError actCorrHit estIndepHit == 5
#guard absError actCorrHit estFdHit == 0
#guard absError actCorrHit ivCompHit.estimate == 0

-- Correlated negative control (inconsistent pair `c0 = 1 ∧ c1 = 20`, actual = 0):
-- Composite exact catches 0 (error = 0), while FD-blended assumes consistency (est = 6)!
private def actCorrMiss :=
  (corrTable.filter (test (.and (.eq (.col 0) (.lit 1)) (.eq (.col 1) (.lit 20))))).length
private def ivCompMiss := cdCorr.conjEqInterval 1 20

#guard actCorrMiss == 0 && ivCompMiss == CardInterval.exact 0
#guard conditionalSelectivityBp cdCorr dCorr0 1 10 == 10000
#guard conditionalSelectivityBp cdCorr dCorr0 1 20 == 0

-- GROUP BY cardinality with and without NULL tuples
private def cdCorrNull := collectCompositeDistribution corrWithNulls [0, 1] 0
private def ivGroupNoNull := groupByInterval corrTable.length (some cdCorr) [3, 3]
private def ivGroupWithNull := groupByInterval corrWithNulls.length (some cdCorrNull) [3, 3]
private def actGroupNoNull := (groupByTuples corrTable [0, 1]).length
private def actGroupWithNull := (groupByTuples corrWithNulls [0, 1]).length

#guard actGroupNoNull == 3 && ivGroupNoNull == CardInterval.exact 3
#guard actGroupWithNull == 5 && ivGroupWithNull.lower ≤ actGroupWithNull && actGroupWithNull ≤ ivGroupWithNull.upper

/-! ## 4. Cardinality Feedback with Source Identity & Epoch Invalidation (`cost.feedback`) -/

private def fbPred : Pred := .and (.eq (.col 0) (.lit 1)) (.eq (.col 1) (.lit 10))
private def fb0 : FeedbackStore :=
  (FeedbackStore.empty.record "orders" fbPred 10).record "items" (.eq (.col 0) (.lit 1)) 7
private def fbBumped := fb0.bumpEpoch "orders"
private def fbInvalidated := fb0.invalidateSource "orders"

#guard fb0.lookup? "orders" fbPred == some 10
#guard fb0.lookup? "items" (.eq (.col 0) (.lit 1)) == some 7
-- Bumping epoch on "orders" invalidates "orders" while keeping "items" intact
#guard fbBumped.lookup? "orders" fbPred == none
#guard fbBumped.lookup? "items" (.eq (.col 0) (.lit 1)) == some 7
-- Explicit invalidation clears "orders" while keeping "items" intact
#guard fbInvalidated.lookup? "orders" fbPred == none
#guard fbInvalidated.lookup? "items" (.eq (.col 0) (.lit 1)) == some 7
-- Feedback reconciliation never escapes certified bounds
#guard (fb0.applyToInterval "orders" fbPred (CardInterval.ofBounds 0 5 20)).estimate == 10
#guard (fb0.applyToInterval "orders" fbPred (CardInterval.exact 5)) == CardInterval.exact 5

/-! ## 5. Index Dives & Budget-Gated Fallback (`cost.index-dives`) -/

private def idxSkew := SortedKeyIndex.build skewedTable 0 0
private def idxUnif := SortedKeyIndex.build uniformTable 0 0

#guard (idxSkew.sliceBetween 2 5).length == 4
#guard idxSkew.recordsInRange (.between 2 5) == 4
#guard (idxUnif.sliceBetween 3 7).length == 10
#guard idxUnif.recordsInRange (.gt 2) == actSkewGt2 || idxSkew.recordsInRange (.gt 2) == actSkewGt2
#guard idxSkew.recordsInRange (.gt 2) == actSkewGt2
#guard idxSkew.recordsInRange (.eq 1) == actSkewEq1

-- Within budget (`maxDiveRanges = 2`): exact dive
#guard estimateRangesWithDive (some idxSkew) dSkewed [.eq 1] 2 == CardInterval.exact 15
-- Over budget (`maxDiveRanges = 1` with 2 ranges): falls back to histogram/distribution
#guard estimateRangesWithDive (some idxSkew) dSkewed [.gt 2, .lt 2] 1 ==
  estimateRangesWithDive none dSkewed [.gt 2, .lt 2] 1

theorem skew_sliceBetween_exact :
    (idxSkew.sliceBetween 2 5).length = idxSkew.recordsInRange (.between 2 5) :=
  SortedKeyIndex.sliceBetween_length_eq (SortedKeyIndex.build_represents skewedTable 0 0).1 2 5

/-! ## 6. Secondary-Engine Stats & Planner Support Functions (`cost.secondary-stats`, `cost.support-functions`) -/

private def primaryDB : DB := fun n =>
  if n == "uniform" then uniformTable
  else if n == "skewed" then skewedTable
  else if n == "corr" then corrTable
  else []

private def baseStats : Stats := Stats.collect primaryDB

private def secProvider : SecondaryStatsProvider where
  active s := s == "skewed" || s == "stale_tbl"
  fresh s := s == "skewed"
  rowCountHook s := if s == "skewed" then some 20 else if s == "stale_tbl" then some 999 else none
  ndvHook s c := if s == "skewed" && c == 0 then some 9999 else none

private def secStats := secProvider.applyToStats baseStats

-- Active & fresh "skewed": out-of-range NDV 9999 clamped to rowCount 20!
#guard (secStats.columns "skewed" 0).distinct == some 20
-- Stale "stale_tbl" and inactive "uniform": fall back to primary stats!
#guard secStats.rows "stale_tbl" == baseStats.rows "stale_tbl"
#guard secStats.rows "uniform" == 20 && (secStats.columns "uniform" 0).distinct == some 10

private def customHook : SupportFunction where
  name := "custom.hot-pred"
  selectivityBp? p :=
    if p == .eq (.col 0) (.lit 99) then some 25000 -- adversarial > 10000, must clamp!
    else if p == .eq (.col 0) (.lit 77) then some 250
    else none

private def supReg : SupportRegistry :=
  (SupportRegistry.empty.register standardRangeSupport).register customHook

#guard supReg.selectivityBp? (.eq (.col 0) (.lit 99)) == some 10000
#guard supReg.selectivityBp? (.eq (.col 0) (.lit 77)) == some 250
#guard supReg.selectivityBp? (.eq (.col 0) (.lit 1)) == none
#guard supReg.deriveRange? (.gt (.col 0) (.lit 2)) == some (0, .gt 2)

/-! ## 7. Unified `StatsProvider` & Equal-Row Decision Differentiation -/

private def provider : StatsProvider :=
  { StatsProvider.ofDB primaryDB ["uniform", "skewed", "corr"] 4 2 0 with
    composites := fun s cols =>
      if s == "corr" && cols == [0, 1] then some cdCorr else none
    indexes := fun s c =>
      if s == "skewed" && c == 0 then some idxSkew else none
    feedback := fb0
    support := supReg }

private def uniformPlanStats : Stats := provider.toStats (some "uniform")
private def skewedPlanStats : Stats := provider.toStats (some "skewed")
private def corrPlanStats : Stats := provider.toStats (some "corr")

-- Equal-row tables ("uniform" vs "skewed", both 20 rows):
-- Filter `col 0 = 1` selectivity is 1000 bp (2 rows) on uniform vs 7500 bp (15 rows) on skewed!
#guard uniformPlanStats.rows "uniform" == 20 && skewedPlanStats.rows "skewed" == 20
#guard uniformPlanStats.selectivity (.eq (.col 0) (.lit 1)) == 1000
#guard skewedPlanStats.selectivity (.eq (.col 0) (.lit 1)) == 7500
#guard Node.cardinality uniformPlanStats (fun _ => 20) (.filter (.eq (.col 0) (.lit 1)) 0) == 2
#guard Node.cardinality skewedPlanStats (fun _ => 20) (.filter (.eq (.col 0) (.lit 1)) 0) == 15

-- Correlated table through `StatsProvider`: composite stats yield 5000 bp (10/20 rows) instead of 2500 bp (5/20)!
#guard corrPlanStats.selectivity fbPred == 5000
#guard Node.cardinality corrPlanStats (fun _ => 20) (.filter fbPred 0) == 10

-- Repeated-source DAG diamond (`[0, 1, 0]`): refreshing/invalidating one source leaves the other intact
private def repeatedGraph : MultiRoot :=
  ⟨[.filter (.eq (.col 0) (.lit 1)) 0, .scan "skewed"], [0, 1, 0]⟩

#guard (repeatedGraph.eval primaryDB).map List.length == [15, 20, 15]

/-! ## 8. Tied Buckets, Sampled vs Certified Bounds, Stale Snapshots, and Multi-Stage DAG Tracing -/

private def tiedAllNums : List ℚ := List.replicate 8 (5 : ℚ)
private def tiedTwoNums : List ℚ := (List.replicate 4 (1 : ℚ)) ++ (List.replicate 4 (5 : ℚ))

private def hWidthTiedAll := buildEquiWidth tiedAllNums 4
private def hDepthTiedAll := buildEquiDepth tiedAllNums 4
private def hDepthTiedTwo := buildEquiDepth tiedTwoNums 4

-- Frequency conservation & tied-bucket exactness
#guard (hWidthTiedAll.buckets.map (·.count)).sum == 8
#guard (hDepthTiedAll.buckets.map (·.count)).sum == 8
#guard hWidthTiedAll.eqLower 5 == 8 && hWidthTiedAll.eqUpper 5 == 8
#guard hDepthTiedAll.eqLower 5 == 8 && hDepthTiedAll.eqUpper 5 == 8
#guard (hDepthTiedTwo.buckets.map (·.count)).sum == 8
#guard tiedTwoNums.dedup.length ≤ (hDepthTiedTwo.buckets.map (·.distinct)).sum
#guard (hDepthTiedTwo.buckets.map (·.distinct)).sum ≤ tiedTwoNums.length

-- Sampled vs certified bounds
private def dSampledSkew := collectSampledColumnDistribution (skewedTable.take 5) 20 0 4 2 0
#guard dSampledSkew.provenance.isSampled == true
#guard dSampledSkew.provenance.isExactFresh == false
#guard (dSampledSkew.filterGtInterval 2).lower == 0 && (dSampledSkew.filterGtInterval 2).upper == 20

-- Stale snapshots across column, composite, index, feedback, and secondary providers
private def staleComp := { cdCorr with provenance := { cdCorr.provenance with stale := true } }
private def staleIdx := { idxSkew with provenance := { idxSkew.provenance with stale := true } }
#guard staleComp.provenance.isExactFresh == false
#guard (staleComp.conjEqInterval 1 10).lower == 0 && (staleComp.conjEqInterval 1 10).upper == 20
#guard estimateRangesWithDive (some staleIdx) dSkewed [.eq 1] 2 ==
  estimateRangesWithDive none dSkewed [.eq 1] 2

-- Closed-range (`between`) index dive through standardRangeSupport + StatsProvider
private def betweenPred : Pred :=
  .and (.neg (.gt (.lit (.num 2)) (.col 0))) (.neg (.gt (.col 0) (.lit (.num 5))))
private def actSkewBetween := (skewedTable.filter (test betweenPred)).length
#guard supReg.deriveRange? betweenPred == some (0, .between 2 5)
#guard provider.filterInterval "skewed" betweenPred == CardInterval.exact actSkewBetween
#guard actSkewBetween == 4

-- Secondary provenance preservation & table-function support hook
private def secWithProv : SecondaryStatsProvider where
  active s := s == "skewed" || s == "stale_tbl"
  fresh s := s == "skewed"
  provenance s := if s == "skewed" then { method := .exact, epoch := 7, stale := false }
                  else { method := .synthetic, epoch := 0, stale := true }
  rowCountHook s := if s == "skewed" then some 20 else none

#guard (secWithProv.effectiveProvenance "skewed" { method := .exact, epoch := 0, stale := false }).epoch == 7
#guard (secWithProv.effectiveProvenance "stale_tbl" { method := .exact, epoch := 3, stale := false }).epoch == 3

-- Multi-stage DAG alias propagation (`scan -> project -> filter`) + missing-stats fallback
private def mixedDB : DB := fun n => if n == "mixed" then mixedTable else []
private def mixedProv : StatsProvider := StatsProvider.ofDB mixedDB ["mixed"] 4 2 0
private def aliasDag : Graph :=
  [.filter (.eq (.col 0) (.lit 200)) 0,
   .project [.col 1, .col 0] 0,
   .scan "mixed"]
private def tracedAlias := mixedProv.traceSummaries (fun _ => 2) aliasDag
private def evalAlias := tables mixedDB aliasDag

-- Stage-by-stage estimated vs observed cardinalities:
-- scan ("mixed"): est=6, obs=6; project ([col 1, col 0]): est=6, obs=6; filter (alias0 = 200): est=1, obs=2
#guard (read tracedAlias 2).rowCount == 6 && (read evalAlias 2).length == 6
#guard (read tracedAlias 1).rowCount == 6 && (read evalAlias 1).length == 6
#guard (read tracedAlias 1).col 0 == ColumnSummary.ofTable mixedTable 1 0
#guard (read tracedAlias 0).rowCount == 1 && (read evalAlias 0).length == 2
-- Fallback path for missing table ("missing"): base rows = 0, unknownFallback preserves MassConserved
private def fallbackDag : Graph := [.filter (.eq (.col 0) (.lit 1)) 0, .scan "missing"]
private def tracedFallback := mixedProv.traceSummaries (fun _ => 2) fallbackDag
#guard (read tracedFallback 1).rowCount == 0 && (read tracedFallback 0).rowCount == 0

-- Feedback legality non-interference: adversarial observation cannot change certified bounds
private def advFb := FeedbackStore.empty.record "skewed" (.eq (.col 0) (.lit 1)) 999999
private def advProv := { provider with feedback := advFb }
#guard (advProv.filterInterval "skewed" (.eq (.col 0) (.lit 1))) == CardInterval.exact 15

private def joinInput : PlanStats :=
  { rows := 100000, origins := some [some ("s",0), some ("s",1)] }
private def joinStats : Stats :=
  { rows := fun _ => 100000, columns := fun _ _ =>
      { distinct := some 100000, lower := some 0, upper := some 100000 } }
private def mixedJoin : Pred := .and (.gt (.lit 25000) (.col 3)) (.eq (.col 2) (.col 0))
#guard provider.joinRows? joinStats joinInput joinInput .inner mixedJoin == some 25000
#guard provider.joinRows? joinStats joinInput joinInput .anti mixedJoin == some 75000

-- A tenfold increase in pair multiplicity must not erase the anti side.
#guard provider.joinRows? joinStats joinInput { joinInput with rows := 1000000 }
  .anti mixedJoin == some 75000

-- Semi-join upper bound (Q18-like): orders (1.5M, NDV 1.5M) semi-joined with small HAVING right side (57 rows)
private def ordersStats : Stats :=
  { rows := fun n => if n == "orders" then 1500000 else if n == "lineitem" then 6000000 else 0
    columns := fun n c =>
      if n == "orders" && c == 0 then { distinct := some 1500000 }
      else if n == "lineitem" && c == 0 then { distinct := some 1500000 }
      else if n == "lineitem" && c == 1 then { distinct := some 2500, lower := some 8035, upper := some 10590 }
      else {} }
private def ordersInput : PlanStats :=
  { rows := 1500000, origins := some [some ("orders", 0)] }
private def havingRight : PlanStats :=
  { rows := 57, origins := some [some ("lineitem", 0)] }
#guard provider.joinRows? ordersStats ordersInput havingRight .semi (.eq (.col 0) (.col 1)) == some 57
-- Semi-join on lineitem (6M, NDV 1.5M) with 57 keys scales by 57 / 1.5M => 228 rows
private def lineitemInput : PlanStats :=
  { rows := 6000000, origins := some [some ("lineitem", 0), some ("lineitem", 1)] }
#guard provider.joinRows? ordersStats lineitemInput havingRight .semi (.eq (.col 0) (.col 2)) == some 228

-- Anti-join floor (Q16/Q22-like): non-empty inputs never collapse to 0
private def custFiltered : PlanStats :=
  { rows := 22000, origins := some [some ("cust", 0)] }
private def ordersLarge : PlanStats :=
  { rows := 1500000, origins := some [some ("ord", 0)] }
private def antiStats : Stats :=
  { rows := fun n => if n == "cust" then 150000 else 1500000
    columns := fun n _ => if n == "cust" then { distinct := some 150000 } else { distinct := some 100000 } }
#guard provider.joinRows? antiStats custFiltered ordersLarge .anti (.eq (.col 0) (.col 1)) == some 5500
#guard DAG.joinEstimate antiStats (.eq (.col 0) (.col 1)) 800000 5000 .anti none == 200000

-- Aggregate group-count NDV bound (Q7-like): year(l_shipdate) uses date range (upper-lower)/365 + 1 = 8
private def q7Input : PlanStats :=
  { rows := 921646
    origins := some [some ("n1", 0), some ("n2", 0), some ("lineitem", 1)]
    colNdvs := [(0, 2), (1, 2)] }
private def q7Spec : Grouping :=
  { keys := [.col 0, .col 1, .call .year (.col 2) (.lit .null)], calls := [] }
#guard provider.groupRows ordersStats q7Input q7Spec == 32

-- Aggregate with unknown date range for .call .year bounds NDV by 10
private def q7UnknownStats : Stats :=
  { rows := fun _ => 921646, columns := fun _ _ => {} }
#guard provider.groupRows q7UnknownStats q7Input q7Spec == 40

-- Q11 unique-key join cardinality bounds:
-- nation filtered to 1 row (NDV 25), supplier (10k, s_nationkey NDV 25, s_suppkey NDV 10k),
-- partsupp (800k, ps_suppkey NDV 10k).
private def q11Stats : Stats :=
  { rows := fun n =>
      if n == "nation" then 25
      else if n == "supplier" then 10000
      else if n == "partsupp" then 800000
      else 0
    columns := fun n c =>
      if n == "nation" && c == 0 then { distinct := some 25 }
      else if n == "supplier" && c == 0 then { distinct := some 10000 }
      else if n == "supplier" && c == 1 then { distinct := some 25 }
      else if n == "partsupp" && c == 0 then { distinct := some 10000 }
      else {} }
private def q11Nation1 : PlanStats :=
  { rows := 1, origins := some [some ("nation", 0)] }
private def q11Supplier : PlanStats :=
  { rows := 10000, origins := some [some ("supplier", 0), some ("supplier", 1)] }
private def q11SupplierNation : PlanStats :=
  { rows := 400, origins := some [some ("supplier", 0), some ("supplier", 1), some ("nation", 0)],
    colNdvs := [(0, 400), (1, 1), (2, 1)] }
private def q11Partsupp : PlanStats :=
  { rows := 800000, origins := some [some ("partsupp", 0)] }
-- supplier (10,000) ⋈ nation (1) on s_nationkey = n_nationkey => 400 (≤ 10,000)
#guard provider.joinRows? q11Stats q11Supplier q11Nation1 .inner (.eq (.col 1) (.col 2)) == some 400
-- partsupp (800,000) ⋈ supplier_nation (400) on ps_suppkey = s_suppkey => 32,000 (≤ 800,000)
#guard provider.joinRows? q11Stats q11Partsupp q11SupplierNation .inner (.eq (.col 0) (.col 1)) == some 32000
-- Missing right NDV with singleton right (r.rows = 1) still uses left NDV and stays ≤ l.rows
private def q11Anon1 : PlanStats := { rows := 1, origins := some [none] }
#guard provider.joinRows? q11Stats q11Supplier q11Anon1 .inner (.eq (.col 1) (.col 2)) == some 400
-- Missing NDV on both sides with singleton right stays ≤ l.rows
private def q11AnonLeft : PlanStats := { rows := 800000, origins := some [none] }
#guard (provider.joinRows? q11Stats q11AnonLeft q11Anon1 .inner (.eq (.col 0) (.col 1))).any (· ≤ 800000)
-- Missing left NDV with unique right key clamps to ≤ l.rows (never explodes to 800k * 400 / 2)
#guard provider.joinRows? q11Stats q11AnonLeft q11SupplierNation .inner (.eq (.col 0) (.col 1)) == some 800000
-- Multi-key unique join clamps to ≤ min l.rows r.rows
private def multiUniqueL : PlanStats :=
  { rows := 1000, origins := some [none, none], colNdvs := [(0, 50), (1, 20)] }
private def multiUniqueR : PlanStats :=
  { rows := 5000, origins := some [none, none], colNdvs := [(0, 100), (1, 50)] }
#guard provider.joinRows? q11Stats multiUniqueL multiUniqueR .inner
  (.and (.eq (.col 0) (.col 2)) (.eq (.col 1) (.col 3))) == some 1000

-- Q7 regression: non-equi join on two 1-row inputs must never round down to 0
private def q7Nation1 : PlanStats :=
  { rows := 1, origins := some [some ("nation", 0), some ("nation", 1)] }
private def q7DisjPred : Pred :=
  .or (.and (.eq (.col 1) (.lit (.scalar (.text "FRANCE"))))
            (.eq (.col 3) (.lit (.scalar (.text "GERMANY")))))
      (.and (.eq (.col 1) (.lit (.scalar (.text "GERMANY"))))
            (.eq (.col 3) (.lit (.scalar (.text "FRANCE")))))
#guard (provider.planStep q11Stats (fun _ => q7Nation1)
  (.join .inner q7DisjPred 0 1) 0).rows == 1
-- Proven-empty predicate (.const false) still yields 0
#guard (provider.planStep q11Stats (fun _ => q7Nation1)
  (.join .inner (.const false) 0 1) 0).rows == 0
-- Filter on a 1-row input with non-false predicate does not round down to 0
#guard provider.filterRows q7Nation1 q7DisjPred 0 == 1
-- Base filter interval without profile on a 1-row table does not round down to 0
private def oneRowProvider : StatsProvider :=
  { base := { rows := fun _ => 1 } }
#guard (oneRowProvider.baseFilterInterval "t" (.gt (.col 0) (.lit (.num 0)))).estimate == 1
-- Q15 regression: single-key aggregate sets distinct = rows and tableSpool propagates it
private def q15AggInput : PlanStats :=
  { rows := 216281, origins := some [none, none] }
private def q15AggSpec : Grouping :=
  { keys := [.col 0], calls := [{ fn := .sum (.col 1) }] }
private def q15AggOut : PlanStats :=
  provider.planStep q11Stats (fun _ => q15AggInput) (.aggregate q15AggSpec 0) 8565
private def q15SpoolOut : PlanStats :=
  provider.planStep q11Stats (fun _ => q15AggOut) (.tableSpool 0) q15AggOut.rows
#guard q15AggOut.colNdvs.lookup 0 == some q15AggOut.rows
#guard q15SpoolOut.colNdvs.lookup 0 == some q15SpoolOut.rows
#guard (provider.joinRows? q11Stats q11Supplier q15SpoolOut .inner (.eq (.col 0) (.col 2))).any
  (· ≤ 10000)

end SummonDB.Tests.Statistics.Calibration
