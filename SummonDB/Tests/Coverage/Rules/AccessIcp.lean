import SummonDB.Optimizer
import SummonDB.Verification.Coverage
import SummonDB.Physical.Access.IndexScan

namespace SummonDB.Tests.Coverage.AccessIcp
open DAG Physical Verification

/-!
# Topic `access.icp`: index condition pushdown

-- GAP: `access.icp` is **not** a registered rewrite rule. `accessRules`
-- (`SummonDB/Rules/Access/Registry.lean`) contains only `access.values-filter`,
-- `access.prewhere-split`, `access.interleaved`, `access.exclusion`,
-- `access.top-fetch`; no rule id `access.icp` exists in `standardRegistry.rules`
-- and no optimizer rewrite (and therefore no `Optimizer.optimize` / `regression`
-- witness) is possible without a rule id. The topic is realised by the physical
-- access primitives of `SummonDB/Physical/Access/IndexScan.lean`, which this file
-- tests directly:

* `extractPointLookup` splits a filter into non-NULL equality keys plus an ICP
  residual (`PointLookupSpec.residual`);
* `EquiIndex.pointScan` resolves the key range on the index and evaluates the
  residual *inside the bucket*, before the fetch;
* `execFilterWithIndexMetrics` records how many rows the bucket examination touched
  and separates the residual checks from covering probes.

`documentedEvidence` states the closest audited evidence that *is* supported: the
production implementation `EquiIndex.pointScan`, the production correctness theorem
`EquiIndex.pointScan_extract_eq_filter`, and the production selector
`selectAccessPath`. It is not registered with `audit` for `access.icp`, because the
topic has no rule id; it names the real declarations that back the scope.
-/

/-! ## Production predicates, index and instruments -/

/-- `people` rows: `[zip, age]`; the wide payload is irrelevant to the index. -/
private def tableA : Table :=
  [[.num 1, 10], [.num 1, 40], [.num 2, 20], [.null, 5], [.num 1, .null],
   [.num 2, 30], [.num 2, 20], [.num 3, 99]]

/-- Point key on column 0, residual on the non-indexed column 1. -/
private def predIcp : Pred :=
  .and (.eq (.col 0) (.lit (.num 2))) (.gt (.col 1) (.lit (.num 25)))

/-- Bucket `col 0 = 2` holds rows `[2,20]`, `[2,30]`, `[2,20]`; only `[2,30]` passes
    the residual. Indices are preserved. -/
private def expectedIcp : Table := [[.num 2, 30]]

private def predPoint : Pred := .eq (.col 0) (.lit (.num 2))

private def expectedPoint : Table :=
  [[.num 2, 20], [.num 2, 30], [.num 2, 20]]

private def idx : EquiIndex := EquiIndex.build [0] tableA

private def icpMetrics : Table × AccessMetrics :=
  execFilterWithIndexMetrics (.pointLookup (extractPointLookup predIcp)) (some idx)
    predIcp tableA

private def pointMetrics : Table × AccessMetrics :=
  execFilterWithIndexMetrics (.pointLookup (extractPointLookup predPoint)) (some idx)
    predPoint tableA

/-! ## 1. Extraction: keys and ICP residual -/

theorem extractPointLookup_icp :
    (extractPointLookup predIcp).keys = [{ col := 0, val := .num 2 }] ∧
    (extractPointLookup predIcp).residual = .gt (.col 1) (.lit (.num 25)) ∧
    (extractPointLookup predIcp).eligible = true ∧
    (extractPointLookup predIcp).cols = [0] ∧
    (extractPointLookup predIcp).vals = [.num 2] := by
  decide

/-- A covering predicate keeps a trivial residual (.const true), which is what the
    `residualChecks = 0` fast path detects. -/
theorem extractPointLookup_covering :
    (extractPointLookup predPoint).keys = [{ col := 0, val := .num 2 }] ∧
    (extractPointLookup predPoint).residual = .const true ∧
    ((extractPointLookup predPoint).residual == .const true) = true := by decide

/-! ## 2. The residual is evaluated on the bucket and the emitted rows are exact -/

theorem icp_residual_on_bucket :
    idx.pointScan (extractPointLookup predIcp) = expectedIcp ∧
    idx.pointScan (extractPointLookup predIcp) = tableA.filter (test predIcp) ∧
    (tableA.filter (test predIcp)) = expectedIcp := by
  refine ⟨?_, ?_, by decide⟩
  · exact idx.pointScan_extract_eq_filter predIcp tableA rfl (EquiIndex.build_matches [0] tableA)
  · exact idx.pointScan_extract_eq_filter predIcp tableA rfl (EquiIndex.build_matches [0] tableA)

/-- Cost of evaluation: the dedicated index probe inspects only the equality bucket
    (3 rows) instead of the whole 8-row table, which is the point of the topic — rows
    are rejected before the expensive fetch. The covering probe does zero residual
    checks; the ICP probe does one per bucket row. -/
theorem icp_metrics :
    icpMetrics.1 = expectedIcp ∧
    icpMetrics.2.indexLookups = 1 ∧
    icpMetrics.2.bucketRowsExamined = 3 ∧
    icpMetrics.2.residualChecks = 3 ∧
    icpMetrics.2.rowsEmitted = 1 ∧
    icpMetrics.2.rowsScanned = 0 ∧
    icpMetrics.2.usedFallback = false ∧
    pointMetrics.1 = expectedPoint ∧
    pointMetrics.2.bucketRowsExamined = 3 ∧
    pointMetrics.2.residualChecks = 0 ∧
    pointMetrics.2.rowsEmitted = 3 := by
  have hIcpLookup : idx.lookup (extractPointLookup predIcp).vals =
      tableA.filter (fun r => extractKey? (extractPointLookup predIcp).cols r ==
        some (extractPointLookup predIcp).vals) :=
    EquiIndex.build_matches [0] tableA (extractPointLookup predIcp).vals
  have hPtLookup : idx.lookup (extractPointLookup predPoint).vals =
      tableA.filter (fun r => extractKey? (extractPointLookup predPoint).cols r ==
        some (extractPointLookup predPoint).vals) :=
    EquiIndex.build_matches [0] tableA (extractPointLookup predPoint).vals
  have hIcpOut : icpMetrics.1 = expectedIcp := by
    rw [icpMetrics, execFilterWithIndexMetrics_fst,
        execFilterWithIndex_correct predIcp tableA (some idx)
          (fun _ hi => by cases hi; exact EquiIndex.build_matches [0] tableA)
          (.pointLookup (extractPointLookup predIcp)) (by simp)]
    decide
  have hPtOut : pointMetrics.1 = expectedPoint := by
    rw [pointMetrics, execFilterWithIndexMetrics_fst,
        execFilterWithIndex_correct predPoint tableA (some idx)
          (fun _ hi => by cases hi; exact EquiIndex.build_matches [0] tableA)
          (.pointLookup (extractPointLookup predPoint)) (by simp)]
    decide
  refine ⟨hIcpOut, by decide, ?_, ?_, ?_, by decide, by decide,
          hPtOut, ?_, by decide, ?_⟩
  · simp [icpMetrics, execFilterWithIndexMetrics, hIcpLookup]; decide
  · simp [icpMetrics, execFilterWithIndexMetrics, hIcpLookup]; decide
  · rw [icpMetrics, execFilterWithIndexMetrics_emitted, ← icpMetrics, hIcpOut]; decide
  · simp [pointMetrics, execFilterWithIndexMetrics, hPtLookup]; decide
  · rw [pointMetrics, execFilterWithIndexMetrics_emitted, ← pointMetrics, hPtOut]; decide

/-- General soundness of the instrumented entry point: for any predicate and any
    prebuilt index that really matches the table, the emitted table equals the
    reference filter and the recorded emission count is its length. -/
theorem exec_metrics_exact (p : Pred) (t : Table) (prebuilt : Option EquiIndex)
    (hIdx : ∀ i, prebuilt = some i → i.Matches t) :
    (execFilterWithIndexMetrics (.pointLookup (extractPointLookup p)) prebuilt p t).1 =
      t.filter (test p) ∧
    (execFilterWithIndexMetrics (.pointLookup (extractPointLookup p)) prebuilt p t).2.rowsEmitted =
      (t.filter (test p)).length := by
  have h1 := execFilterWithIndexMetrics_fst (.pointLookup (extractPointLookup p)) prebuilt p t
  have h2 := execFilterWithIndexMetrics_emitted (.pointLookup (extractPointLookup p)) prebuilt p t
  have hc := execFilterWithIndex_correct p t prebuilt hIdx (.pointLookup (extractPointLookup p))
    (by simp)
  refine ⟨?_, ?_⟩
  · rw [h1]; exact hc
  · rw [h2, h1]; exact congrArg List.length hc

/-! ## 3. Boundaries: NULL key, NULL residual, duplicates, empty input -/

/-- `col 0 = NULL` is never an eligible point lookup (SQL 3VL: a NULL comparison is
    UNKNOWN), so the tail is kept as residual rather than turned into a key. -/
private def predNullKey : Pred := .eq (.col 0) (.lit .null)

theorem null_key_not_eligible :
    (extractPointLookup predNullKey).keys = [] ∧
    (extractPointLookup predNullKey).residual = .eq (.col 0) (.lit .null) ∧
    (extractPointLookup predNullKey).eligible = false ∧
    (PointLookupSpec.keys (extractPointLookup predNullKey)).isEmpty = true := by decide

/-- A row whose residual column is NULL is rejected by the residual comparison, while
    a row whose key column is NULL never reaches the bucket at all. -/
private def tableNulls : Table :=
  [[.num 1, .null], [.null, 10], [.num 1, 20], [.num 1, 30]]

private def predNullRes : Pred :=
  .and (.eq (.col 0) (.lit (.num 1))) (.gt (.col 1) (.lit (.num 10)))

private def nullIdx : EquiIndex := EquiIndex.build [0] tableNulls

theorem null_cells :
    nullIdx.pointScan (extractPointLookup predNullRes) =
      [[.num 1, 20], [.num 1, 30]] ∧
    nullIdx.pointScan (extractPointLookup predNullRes) =
      tableNulls.filter (test predNullRes) ∧
    (tableNulls.filter (test predNullRes)).length = 2 ∧
    (extractPointLookup predNullRes).keys = [{ col := 0, val := .num 1 }] := by
  refine ⟨?_, ?_, by decide, by decide⟩
  · exact nullIdx.pointScan_extract_eq_filter predNullRes tableNulls rfl
      (EquiIndex.build_matches [0] tableNulls)
  · exact nullIdx.pointScan_extract_eq_filter predNullRes tableNulls rfl
      (EquiIndex.build_matches [0] tableNulls)

/-- Duplicate rows keep multiplicity and encounter order: all three copies of the
    qualifying bucket row survive, and the residual is evaluated on each. -/
private def tableDup : Table :=
  [[.num 1, 20], [.num 1, 20], [.num 1, 5], [.num 1, 20]]

private def dupIdx : EquiIndex := EquiIndex.build [0] tableDup

theorem duplicates_preserved :
    dupIdx.pointScan (extractPointLookup predNullRes) =
      [[.num 1, 20], [.num 1, 20], [.num 1, 20]] ∧
    (dupIdx.pointScan (extractPointLookup predNullRes)).length = 3 ∧
    dupIdx.pointScan (extractPointLookup predNullRes) =
      tableDup.filter (test predNullRes) := by
  have h := dupIdx.pointScan_extract_eq_filter predNullRes tableDup rfl
    (EquiIndex.build_matches [0] tableDup)
  refine ⟨?_, ?_, h⟩
  · rw [h]; decide
  · rw [h]; decide

/-- Empty input: the probe yields nothing and the counters agree. -/
private def emptyIdx : EquiIndex := EquiIndex.build [0] ([] : Table)

theorem empty_input :
    emptyIdx.pointScan (extractPointLookup predNullRes) = [] ∧
    (execFilterWithIndexMetrics (.pointLookup (extractPointLookup predNullRes))
      (some emptyIdx) predNullRes []).2.rowsEmitted = 0 ∧
    (execFilterWithIndexMetrics (.pointLookup (extractPointLookup predNullRes))
      (some emptyIdx) predNullRes []).2.bucketRowsExamined = 0 := by
  have h := emptyIdx.pointScan_extract_eq_filter predNullRes [] rfl
    (EquiIndex.build_matches [0] ([] : Table))
  have hEmptyLookup : emptyIdx.lookup (extractPointLookup predNullRes).vals =
      ([] : Table).filter (fun r => extractKey? (extractPointLookup predNullRes).cols r ==
        some (extractPointLookup predNullRes).vals) :=
    EquiIndex.build_matches [0] ([] : Table) (extractPointLookup predNullRes).vals
  refine ⟨?_, ?_, ?_⟩
  · rw [h]; rfl
  · rw [execFilterWithIndexMetrics_emitted,
        execFilterWithIndexMetrics_fst,
        execFilterWithIndex_correct predNullRes [] (some emptyIdx)
          (fun _ hi => by cases hi; exact EquiIndex.build_matches [0] ([] : Table))
          (.pointLookup (extractPointLookup predNullRes)) (by simp)]
    rfl
  · simp [execFilterWithIndexMetrics, hEmptyLookup]; split <;> rfl

/-! ## 4. Fallback: missing index and mismatched index column list -/

/-- A wrong-column index must not be probed; the result stays exact and the fallback
    flag is raised. -/
private def wrongIdx : EquiIndex := EquiIndex.build [1] tableA

private def missRes : Table × AccessMetrics :=
  execFilterWithIndexMetrics (.pointLookup (extractPointLookup predIcp)) none predIcp tableA

private def mismatchRes : Table × AccessMetrics :=
  execFilterWithIndexMetrics (.pointLookup (extractPointLookup predIcp)) (some wrongIdx)
    predIcp tableA

theorem fallback_exact :
    missRes.1 = tableA.filter (test predIcp) ∧
    missRes.1 = expectedIcp ∧
    missRes.2.usedFallback = true ∧
    missRes.2.rowsScanned = 8 ∧
    mismatchRes.1 = tableA.filter (test predIcp) ∧
    mismatchRes.1 = expectedIcp ∧
    mismatchRes.2.usedFallback = true ∧
    mismatchRes.2.indexLookups = 0 := by decide

/-! ## 5. Cost-based selection -/

private def capsAffordable : AccessCapabilities :=
  { hasIndex := fun c => c == [0], prices := { work := 1, seqIO := 200, randIO := 1 } }

private def capsExpensiveRand : AccessCapabilities :=
  { hasIndex := fun c => c == [0], prices := { work := 1, seqIO := 1, randIO := 5000 } }

private def capsNoIndex : AccessCapabilities := { hasIndex := fun _ => false }

theorem selection :
    (selectAccessPath {} capsAffordable 8 1 predIcp).path =
      .pointLookup (extractPointLookup predIcp) ∧
    (selectAccessPath {} capsAffordable 8 1 predIcp).estimatedCost <
      estimateAccessCost {} 8 1 predIcp .fullScan capsAffordable.prices 64 4096 ∧
    (selectAccessPath {} capsExpensiveRand 8 1 predIcp).path = .fullScan ∧
    (selectAccessPath {} capsExpensiveRand 8 1 predIcp).estimatedCost =
      estimateAccessCost {} 8 1 predIcp .fullScan capsExpensiveRand.prices 64 4096 ∧
    (selectAccessPath {} capsNoIndex 8 1 predIcp).path = .fullScan ∧
    (selectAccessPath {} capsAffordable 8 1 predNullKey).path = .fullScan := by decide

/-! ## 6. DAG consumer: the scan shared by a filter and a projection -/

private def dag : MultiRoot :=
  ⟨[.filter predIcp 0, .project [.col 1] 1, .scan "people"], [1, 0]⟩

private def sources : Schemas := fun _ => some [.number, .number]

private def db : DB := fun _ => tableA

/-- The DAG `filter` node (what an unoptimized plan evaluates) produces the same rows
    the index probe emits; the projection consumer then reads the residual column. -/
theorem dag_filter_matches_pointscan :
    (DAG.Node.filter predIcp 0).exec db (fun _ => tableA) = expectedIcp ∧
    idx.pointScan (extractPointLookup predIcp) =
      (DAG.Node.filter predIcp 0).exec db (fun _ => tableA) := by
  have h : (DAG.Node.filter predIcp 0).exec db (fun _ => tableA) = expectedIcp := by decide
  refine ⟨h, ?_⟩
  rw [h]
  exact idx.pointScan_extract_eq_filter predIcp tableA rfl (EquiIndex.build_matches [0] tableA)

/-- Same scan feeding two consumers: filter then projection over the residual column,
    sharing the repeated scan root. -/
private def shared : MultiRoot :=
  ⟨[.project [.col 1] 0, .filter predIcp 0, .scan "people"], [0, 1, 1]⟩

theorem shared_consumers :
    shared.validate sources = some [[.number], [.number, .number], [.number, .number]] ∧
    shared.eval db = [[[.num 30]], expectedIcp, expectedIcp] ∧
    (⟨[.filter predIcp 0, .scan "people"], [0]⟩ : MultiRoot).validate sources =
      some [[.number, .number]] := by
  decide

/-! ## 7. Independent explicit expectations (regression, not derived by the checker) -/

private def expectedRows : Table := [[.num 2, 30]]
private def expectedPointRows : Table := [[.num 2, 20], [.num 2, 30], [.num 2, 20]]

theorem independent_expectations :
    expectedIcp = expectedRows ∧
    expectedPoint = expectedPointRows ∧
    icpMetrics.1 = expectedRows ∧
    pointMetrics.1 = expectedPointRows ∧
    (tableA.filter (test predIcp)) = expectedRows ∧
    (tableA.filter (test predPoint)) = expectedPointRows ∧
    (tableA.filter (test predNullKey)) = [] := by
  refine ⟨by decide, by decide, ?_, ?_, by decide, by decide, by decide⟩
  · rw [icpMetrics, execFilterWithIndexMetrics_fst,
        execFilterWithIndex_correct predIcp tableA (some idx)
          (fun _ hi => by cases hi; exact EquiIndex.build_matches [0] tableA)
          (.pointLookup (extractPointLookup predIcp)) (by simp)]
    decide
  · rw [pointMetrics, execFilterWithIndexMetrics_fst,
        execFilterWithIndex_correct predPoint tableA (some idx)
          (fun _ hi => by cases hi; exact EquiIndex.build_matches [0] tableA)
          (.pointLookup (extractPointLookup predPoint)) (by simp)]
    decide

/-! ## 8. Guards: exercised steps of the same production path -/

#guard idx.pointScan (extractPointLookup predIcp) == expectedRows
#guard icpMetrics.1 == expectedRows && icpMetrics.2.bucketRowsExamined == 3 &&
    icpMetrics.2.residualChecks == 3 && icpMetrics.2.rowsEmitted == 1 &&
    icpMetrics.2.rowsScanned == 0 && icpMetrics.2.usedFallback == false
#guard pointMetrics.1 == expectedPointRows && pointMetrics.2.residualChecks == 0 &&
    pointMetrics.2.rowsEmitted == 3
#guard (execFilterWithIndex (.pointLookup (extractPointLookup predIcp)) (some idx) predIcp tableA) ==
    expectedRows
#guard nullIdx.pointScan (extractPointLookup predNullRes) == [[.num 1, 20], [.num 1, 30]]
#guard dupIdx.pointScan (extractPointLookup predNullRes) ==
    [[.num 1, 20], [.num 1, 20], [.num 1, 20]]
#guard (DAG.Node.filter predIcp 0).exec db (fun _ => tableA) == expectedRows
#guard (⟨[.project [.col 1] 0, .filter predIcp 0, .scan "people"], [0, 1, 1]⟩ : MultiRoot).eval db ==
    [[[.num 30]], expectedRows, expectedRows]
#guard (selectAccessPath {} capsAffordable 8 1 predIcp).path ==
    .pointLookup (extractPointLookup predIcp)
#guard (selectAccessPath {} capsExpensiveRand 8 1 predIcp).path == .fullScan
#guard (selectAccessPath {} capsNoIndex 8 1 predIcp).path == .fullScan
#guard missRes.1 == expectedRows && missRes.2.usedFallback == true
#guard mismatchRes.1 == expectedRows && mismatchRes.2.usedFallback == true

/-! ## 9. Audited evidence: closest supported production declarations -/

/-- `access.icp` has no rule id, so `audit` for that topic is unsupported (see the
    GAP note above). The production implementation is `EquiIndex.pointScan`, its
    correctness theorem is `EquiIndex.pointScan_extract_eq_filter`, and the plan
    choice is `selectAccessPath`; `independent_expectations` is the audit-checked
    regression witness. -/
def documentedEvidence : Evidence :=
  ⟨"access.icp", ``EquiIndex.pointScan, ``EquiIndex.pointScan_extract_eq_filter,
   ``selectAccessPath, ``independent_expectations,
   "GAP: no registered rule id access.icp; physical ICP residual evaluated on the index bucket (EquiIndex.pointScan) with explicit expectations"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [documentedEvidence] then throwError msg

end SummonDB.Tests.Coverage.AccessIcp
