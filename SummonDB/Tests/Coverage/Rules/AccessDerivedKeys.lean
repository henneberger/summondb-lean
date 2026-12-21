import SummonDB.Physical.Access.IndexScan
import SummonDB.Semantics.Aggregates
import SummonDB.Verification.Coverage

/-!
# Coverage: `access.derived-keys` — Auto-indexes on materialized derived tables

**GAP (no registered rule).** Production exposes no optimizer rule with the id
`access.derived-keys`; `standardRegistry.rules` contains none of that name and there is
no automatic candidate-index generator over materialized CTEs (`hasIndex` is caller
supplied in `SelectAccessPath`). We therefore test the closest *real* production
primitive: the physical access-path selector `selectAccessPath` feeding a verified
`EquiIndex` point probe over a **materialized aggregated derived table** (the CTE that
would receive an auto-key on its equi-join column). We assert the exact modeled cost
and shape selected for the derived-table point probe, the exact index lookup result,
its operation metrics, and the negative/fallback controls (NULL literal, wrong-key
index, disabled capability), all against concrete, independently written expectations.
-/

namespace SummonDB.Tests.Coverage.AccessDerivedKeys
open SummonDB SummonDB.Physical SummonDB.DAG Verification

/-- Base table `t2` feeding the derived (aggregated) table. -/
private def t2 : Table := [[1, 10], [2, 20], [1, 30], [.null, 5], [2, 40]]

/-- Grouping spec of the inner subquery: `SELECT k, SUM(v) s FROM t2 GROUP BY k`. -/
private def groupSpec : Grouping :=
  { keys := [.col 0], calls := [{ fn := .sum (.col 1) }] }

/-- The materialized derived table / CTE `d`, produced by actually running the grouping. -/
private def derived : Table := Grouping.run groupSpec t2

/-- Independent, hand-written expectation for the derived table. -/
private def derivedExpected : Table := [[1, 40], [2, 60], [.null, 5]]

/-- Equi-join point predicate `d.k = t1.k` where the outer key literal is `1`. -/
private def pointPred : Pred := .eq (.col 0) (.lit 1)

/-- A literal NULL equality, which is NOT a legal index key (SQL 3VL). -/
private def nullPred : Pred := .eq (.col 0) (.lit .null)

/-- Capabilities advertising an auto-key on the derived table's key column `[0]`. -/
private def capsWithKey : AccessCapabilities := { prices := { work := 1 }, hasIndex := fun c => c == [0] }

/-- Capabilities with no available index (auto-key generation disabled). -/
private def capsNoKey : AccessCapabilities := { prices := { work := 1 }, hasIndex := fun _ => false }

/-- The auto-index that "keeping the used one" would build on the derived key column. -/
private def autoIndex : EquiIndex := EquiIndex.build [0] derived

/-- An index built on the wrong column, to exercise the verified fallback. -/
private def wrongIndex : EquiIndex := EquiIndex.build [1] derived

/-- Selector with the auto-key available. -/
private def selOn : AccessCandidate := selectAccessPath {} capsWithKey 3 1 pointPred

/-- Selector with the auto-key disabled. -/
private def selOff : AccessCandidate := selectAccessPath {} capsNoKey 3 1 pointPred

/-- Selected path when the point predicate is a NULL-literal comparison. -/
private def selNull : AccessCandidate :=
  selectAccessPath {} (capsWithKey) 3 0 nullPred

/-- Execute the selected auto-index probe on the derived table. -/
private def probeMetrics : Table × AccessMetrics :=
  execFilterWithIndexMetrics selOn.path (some autoIndex) pointPred derived

/-- Execute with the disabled capability: must fall back to a full scan, exact results. -/
private def scanMetrics : Table × AccessMetrics :=
  execFilterWithIndexMetrics selOff.path (some autoIndex) pointPred derived

/-- Execute with a mismatched index: must fall back, exact results, `usedFallback = true`. -/
private def mismatchMetrics : Table × AccessMetrics :=
  execFilterWithIndexMetrics (.pointLookup (extractPointLookup pointPred)) (some wrongIndex)
    pointPred derived

/-- Independent, hand-written expectation for the point probe: only key `1` survives. -/
private def probeExpected : Table := [[1, 40]]

/-- Independent expectation of the true output schema / result of the derived table. -/
private def derivedSchema : Schema := [.number, .number]

/-! ## Registration boundary and soundness of the real primitive -/

-- The full auto-index point scan through the selector is exact for every derived table.
theorem probe_sound (d : Table) (p : Pred) (idx : EquiIndex)
    (hCols : idx.cols = (extractPointLookup p).cols) (hIdx : idx.Matches d) :
    idx.pointScan (extractPointLookup p) = d.filter (test p) :=
  idx.pointScan_extract_eq_filter p d hCols hIdx

-- `selectAccessPath` never selects a path more expensive than the full-scan baseline when
-- the auto-key is available on the derived column, i.e. a kept index is cost-justified.
theorem selector_keeps_baseline_bound (w : Weights) (caps : AccessCapabilities)
    (inputRows outRows : Nat) (p : Pred) :
    let spec := extractPointLookup p
    let score := fun path =>
      estimateAccessCost w inputRows outRows p path caps.prices caps.rowBytes caps.pageBytes
    (selectAccessPath w caps inputRows outRows p).estimatedCost ≤ score .fullScan ∧
    (spec.eligible && caps.hasIndex spec.cols →
      (selectAccessPath w caps inputRows outRows p).estimatedCost ≤ score (.pointLookup spec)) :=
  selectAccessPath_optimal w caps inputRows outRows p

-- End-to-end selection theorem: executing the selected path equals a plain filter.
theorem selector_exec_eq (db : DB) (get : Nat → Table) (w : Weights) (caps : AccessCapabilities)
    (inputRows outRows : Nat) (p : Pred) (i : Nat) (prebuilt : Option EquiIndex)
    (hIdx : ∀ idx, prebuilt = some idx → idx.Matches (get i)) :
    execFilterWithIndex (selectAccessPath w caps inputRows outRows p).path prebuilt p (get i) =
      (Node.filter p i).exec db get :=
  selectAccessPath_node_exec_eq db get w caps inputRows outRows p i prebuilt hIdx

-- The built auto-index matches the derived table it was built over.
theorem autoIndex_matches : autoIndex.Matches derived :=
  EquiIndex.build_matches [0] derived

/-! ## Concrete contract: exact derived table, selector shape, cost and metrics -/

private theorem derived_eq : derived = derivedExpected := by
  have h1 : (10 : Rat) + (30 + 0) = 40 := by
    rw [show (30 : Rat) + 0 = 30 from by simp]
    exact (Rat.intCast_add 10 30).symm
  have h2 : (20 : Rat) + (40 + 0) = 60 := by
    rw [show (40 : Rat) + 0 = 40 from by simp]
    exact (Rat.intCast_add 20 40).symm
  have h3 : (5 : Rat) + 0 = 5 := by simp
  have hnum : ∀ (q : Rat), (Cell.scalar (Atom.num q)).number? = some q := fun _ => rfl
  have h_eq12 : ((2 : Cell) == 1) = false := by decide
  have h_eq1n : ((Cell.null : Cell) == 1) = false := by decide
  have h_eq2n : ((Cell.null : Cell) == 2) = false := by decide
  have h_eq12' : ((1 : Cell) == 2) = false := by decide
  have h_eq1n' : ((1 : Cell) == .null) = false := by decide
  have h_eq2n' : ((2 : Cell) == .null) = false := by decide
  simp [derived, derivedExpected, groupSpec, t2, Grouping.run, project, Expr.eval,
    Row.atCol, List.zipIdx, List.elem, AggCall.run, Aggregate.eval, orderRows,
    List.filter, test, Pred.eval, List.filterMap, numbers, finishSum,
    show ([[1], [2], [1], [.null], [2]] : Table).eraseDups = [[1], [2], [.null]] by decide,
    h_eq12, h_eq1n, h_eq2n, h_eq12', h_eq1n', h_eq2n',
    show (10 : Cell) = .num 10 from rfl,
    show (20 : Cell) = .num 20 from rfl,
    show (30 : Cell) = .num 30 from rfl,
    show (40 : Cell) = .num 40 from rfl,
    show (5 : Cell) = .num 5 from rfl,
    show (60 : Cell) = .num 60 from rfl,
    Cell.num, Cell.number?, h1, h2, h3]
  exact ⟨(Rat.intCast_add 10 30).symm, (Rat.intCast_add 20 40).symm⟩

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
theorem regression :
    -- the derived table is exactly the hand-written aggregate
    derived = derivedExpected ∧
    -- a valid schema/width contract on the derived materialization
    (Grouping.run groupSpec t2).length = 3 ∧
    derivedSchema.accepts ([1, 40] : Row) ∧
    ¬ derivedSchema.accepts ([.null, 5, 9] : Row) ∧
    -- the auto-key-capable selector picks the pointLookup path at lower cost than full scan
    selOn.path = .pointLookup (extractPointLookup pointPred) ∧
    selOn.estimatedCost = 1 ∧
    selOn.estimatedCost <
      estimateAccessCost {} 3 1 pointPred .fullScan { work := 1 } 64 4096 ∧
    -- with the auto-key disabled the selector stays on the full scan baseline
    selOff.path = .fullScan ∧
    selOff.estimatedCost = estimateAccessCost {} 3 1 pointPred .fullScan { work := 1 } 64 4096 ∧
    -- a NULL-literal predicate is not an eligible index key; no index is chosen
    (extractPointLookup nullPred).eligible = false ∧
    selNull.path = .fullScan ∧
    -- exact index lookup result and its operation counters
    probeMetrics.1 = probeExpected ∧
    probeMetrics.2.indexLookups = 1 ∧
    probeMetrics.2.bucketRowsExamined = 1 ∧
    probeMetrics.2.residualChecks = 0 ∧
    probeMetrics.2.rowsEmitted = 1 ∧
    probeMetrics.2.usedFallback = false ∧
    -- disabled capability stays on a full scan with exact rows (no fallback flag)
    scanMetrics.1 = probeExpected ∧
    scanMetrics.2.usedFallback = false ∧
    -- mismatched index falls back with exact rows and flags the fallback
    mismatchMetrics.1 = probeExpected ∧
    mismatchMetrics.2.usedFallback = true := by
  have hlen : (Grouping.run groupSpec t2).length = 3 := by
    change derived.length = 3; rw [derived_eq]; rfl
  have hauto : autoIndex = EquiIndex.build [0] derivedExpected := by
    unfold autoIndex; rw [derived_eq]
  have hwrong : wrongIndex = EquiIndex.build [1] derivedExpected := by
    unfold wrongIndex; rw [derived_eq]
  have hpm : probeMetrics = execFilterWithIndexMetrics selOn.path
      (some (EquiIndex.build [0] derivedExpected)) pointPred derivedExpected := by
    unfold probeMetrics; rw [hauto, derived_eq]
  have hsm : scanMetrics = execFilterWithIndexMetrics selOff.path
      (some (EquiIndex.build [0] derivedExpected)) pointPred derivedExpected := by
    unfold scanMetrics; rw [hauto, derived_eq]
  have hmm : mismatchMetrics = execFilterWithIndexMetrics (.pointLookup (extractPointLookup pointPred))
      (some (EquiIndex.build [1] derivedExpected)) pointPred derivedExpected := by
    unfold mismatchMetrics; rw [hwrong, derived_eq]
  have hselOn : selOn.path = .pointLookup (extractPointLookup pointPred) := by decide
  have hselOff : selOff.path = .fullScan := by decide
  have hspec : extractPointLookup pointPred = { keys := [{ col := 0, val := 1 }], residual := .const true } := by decide
  have hlookup : (EquiIndex.build [0] derivedExpected).lookup [1] = probeExpected := by
    have hm : (EquiIndex.build [0] derivedExpected).Matches derivedExpected :=
      EquiIndex.build_matches [0] derivedExpected
    have hcols : (EquiIndex.build [0] derivedExpected).cols = (extractPointLookup pointPred).cols := by decide
    have hps := (EquiIndex.build [0] derivedExpected).pointScan_extract_eq_filter pointPred derivedExpected hcols hm
    simp only [EquiIndex.pointScan, hspec, PointLookupSpec.vals, List.map,
      beq_self_eq_true, ↓reduceIte] at hps
    rw [hps]
    decide
  have hpm_fst : probeMetrics.1 = probeExpected := by
    rw [hpm, hselOn]
    simp [execFilterWithIndexMetrics_fst]
    rw [execFilterWithIndex_correct pointPred derivedExpected _ (fun idx h => by
      injection h with h; subst h; exact EquiIndex.build_matches [0] derivedExpected) _ (by
      right; left; rfl)]
  have hpm_snd : probeMetrics.2 = { indexLookups := 1, bucketRowsExamined := 1, residualChecks := 0, rowsEmitted := 1, usedFallback := false } := by
    rw [hpm, hselOn]
    simp [execFilterWithIndexMetrics, hspec, PointLookupSpec.cols, PointLookupSpec.eligible,
      PointLookupSpec.vals, hlookup, probeExpected]
    rfl
  rw [hpm, hsm, hmm]
  refine ⟨derived_eq, hlen, by decide, by decide, hselOn, by decide, by decide,
    hselOff, by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hpm]; exact hpm_fst
  · rw [← hpm, hpm_snd]
  · rw [← hpm, hpm_snd]
  · rw [← hpm, hpm_snd]
  · rw [← hpm, hpm_snd]
  · rw [← hpm, hpm_snd]
  · rw [hselOff]; simp [execFilterWithIndexMetrics]; decide
  · rw [hselOff]; simp [execFilterWithIndexMetrics]
  · simp [execFilterWithIndexMetrics, hspec, PointLookupSpec.cols, PointLookupSpec.eligible, EquiIndex.build]
    decide
  · simp [execFilterWithIndexMetrics, hspec, PointLookupSpec.cols, PointLookupSpec.eligible, EquiIndex.build]

-- Boundary: the point probe never invents rows; it equals `List.filter` on the derived table.
#guard probeMetrics.1 == derived.filter (test pointPred)
#guard derived.filter (test pointPred) == probeExpected

-- Positive: the auto-key path examines only the matching bucket, not the whole table.
#guard probeMetrics.2.bucketRowsExamined < derived.length
#guard probeMetrics.2.rowsScanned == 0

-- Negative: NULL literal excluded from keys, full-scan fallback for a disabled capability.
#guard (extractPointLookup nullPred).keys.isEmpty
#guard selOff.path == .fullScan
#guard scanMetrics.2.indexLookups == 0

-- Negative: a residual predicate is charged but keeps exact rows.
private def icpPred : Pred := .and (.eq (.col 0) (.lit 1)) (.gt (.col 1) (.lit 0))
private def icpMetrics :=
  execFilterWithIndexMetrics (.pointLookup (extractPointLookup icpPred)) (some (EquiIndex.build [0] derived))
    icpPred derived
#guard icpMetrics.1 == derived.filter (test icpPred)
#guard icpMetrics.2.indexLookups == 1
#guard icpMetrics.2.residualChecks == icpMetrics.2.bucketRowsExamined
#guard icpMetrics.2.usedFallback == false

-- Empty derived table boundary: selector keeps baseline, probe yields no rows.
private def emptyDerived : Table := Grouping.run groupSpec []
private def emptyIdx := EquiIndex.build [0] emptyDerived
private def emptyProbe :=
  execFilterWithIndex (.pointLookup (extractPointLookup pointPred)) (some emptyIdx) pointPred emptyDerived
#guard emptyDerived == []
#guard emptyProbe == []
#guard (selectAccessPath {} capsNoKey 0 0 pointPred).path == .fullScan

-- Duplicate keys in the derived table are all returned by the auto-index lookup.
private def dupDerived : Table := [[1, 40], [1, 90], [2, 60]]
private def dupIdx := EquiIndex.build [0] dupDerived
private def dupProbe :=
  execFilterWithIndex (.pointLookup (extractPointLookup pointPred)) (some dupIdx) pointPred dupDerived
#guard dupProbe == dupDerived.filter (test pointPred)
#guard dupProbe == [[1, 40], [1, 90]]

-- Selector keeps the point lookup only when it is cheaper than the baseline.
#guard selOn.estimatedCost < estimateAccessCost {} 3 1 pointPred .fullScan { work := 1 } 64 4096
#guard selOff.path == .fullScan

-- End-to-end Optimizer.optimize + Execution.execute check over the derived-table point probe
private def derivedPlan : MultiRoot :=
  ⟨[.filter pointPred 0, .aggregate groupSpec 0, .scan "t2"], [0, 1, 0]⟩
private def derivedSources : Schemas := fun _ => some [.number, .number]
private def derivedDB : DB := fun _ => t2
private def derivedOpt : Optimizer :=
  { stats := { rows := fun _ => 5, selectivity := fun _ => 1000 },
    registry := (Registry.create []).get (by decide) }
private def checkE2E (strategy : Strategy) : Bool := Id.run do
  let some r := derivedOpt.optimize { plan := derivedPlan, sources := derivedSources, strategy }
    | return false
  return r.execute derivedDB == [probeExpected, derivedExpected, probeExpected] &&
    r.plan.validate derivedSources == derivedPlan.validate derivedSources &&
    r.cost <= derivedOpt.objective derivedPlan

#guard checkE2E .exact
#guard checkE2E (.bounded 1)
#guard checkE2E (.hep 1)

-- Regression independence: the concrete regression theorem is a separate theorem name.
def evidence : Evidence :=
  ⟨"access.derived-keys", ``selectAccessPath, ``probe_sound, ``Optimizer.optimize, ``regression,
   "Auto-index point probe on a materialized aggregated derived table: exact selection cost, "
   ++ "probing, metrics, NULL/disabled/mismatch/empty/duplicate boundaries, and Optimizer.optimize + execute"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.AccessDerivedKeys
