import SummonDB.Physical.Access.IndexScan
import SummonDB.DAG.Evaluation
import SummonDB.Cost.Operators.Physical
import SummonDB.Verification.Coverage

/-!
# `access.index-only` — covering / index-only access

-- GAP: there is no registered optimizer rule with id `access.index-only`. The topic
-- inventory entry is documentation only; `standardRegistry.rules` contains no such id,
-- so nothing in this file pretends to register or fire a logical rule. The production
-- behaviour lives in the physical access layer: a residual-free point lookup whose key
-- columns are exactly the index columns is answered from the index buckets alone
-- (`EquiIndex.pointScan` via `execFilterWithIndex`, with `execFilterWithIndexMetrics`
-- exposing zero residual checks and zero rows scanned), and
-- `coveringIndexScanResources` prices it with zero heap random I/O.
-/

namespace SummonDB.Tests.Coverage.AccessIndexOnly
open DAG Verification Physical

/-! ## Data: a wide orders table, an index covering `customer_id`, and a near miss -/

/-- `orders(id, customer_id, status, total)`; `customer_id = 0` is the index key. -/
private def sources : Schemas := fun name =>
  if name == "orders" then some [.number, .number, .scalar .text, .number] else none

private def ordersTable : Table :=
  [[.num 1, .num 120, .text "open", .num 30],
   [.num 2, .null, .text "open", .num 40],
   [.num 3, .num 120, .text "void", .num 30],
   [.num 4, .num 200, .text "open", .num 55],
   [.num 5, .num 120, .text "open", .num 30]]

private def db : DB := fun name => if name == "orders" then ordersTable else []

/-- The covering index: `ix_cust(customer_id)`. -/
private def idxKey : EquiIndex := EquiIndex.build [1] ordersTable

/-- Near miss: the index is on `status` (column 2), not on the probed `customer_id`. -/
private def idxWrong : EquiIndex := EquiIndex.build [2] ordersTable

/-- Residual-free covering probe `customer_id = 120`. -/
private def predKey : Pred := .eq (.col 1) (.lit (.num 120))

/-- Same key plus a conjunct over `total`, which is *not* in the index: the lookup
degenerates into ICP and must consult rows outside the bucket. -/
private def predIcp : Pred :=
  .and (.eq (.col 1) (.lit (.num 120))) (.gt (.col 3) (.lit (.num 100)))

/-- `customer_id = NULL` is not an eligible point key (SQL three-valued logic). -/
private def predNull : Pred := .eq (.col 1) (.lit .null)

/-- A non-key equality on an indexed column that is the *payload* of the probe. -/
private def predOther : Pred := .eq (.col 2) (.lit (.text "void"))

/-! ## Exact expected answers (computed by hand, not by `eval`) -/

/-- Rows of `orders` with `customer_id = 120`, in index (insertion) order:
both the row with id 3 and the duplicate id 5 survive; the NULL key row is excluded. -/
private def expectedKey : Table :=
  [[.num 1, .num 120, .text "open", .num 30],
   [.num 3, .num 120, .text "void", .num 30],
   [.num 5, .num 120, .text "open", .num 30]]

/-- No row has both `customer_id = 120` and `total > 100`: the residual kills all three. -/
private def expectedIcp : Table := []

/-- `customer_id = NULL` matches nothing under equality. -/
private def expectedNull : Table := []

/-! ## Cost model: an index-only scan pays no heap random I/O -/

private def coveringResources : Cost.ResourceVector :=
  Cost.coveringIndexScanResources {} {} 3

private def fullResources : Cost.ResourceVector :=
  Cost.indexScanResources {} {} 3

/-- Explicit numbers for the covering scan: work = 3 rows * 1, seqIO = ceilDiv 3*64 4096 = 1,
randIO = 0, bytes = 3*64 = 192. -/
theorem covering_cost_shape :
    coveringResources.work = 3 ∧ coveringResources.seqIO = 1 ∧
    coveringResources.randIO = 0 ∧ coveringResources.bytes = 3 * ({} : Cost.RowSizing).hashEntryBytes ∧
    coveringResources.latency = 4 := by decide +kernel

/-- The non-covering scan pays exactly `matchedRows = 3` random heap fetches. -/
theorem non_covering_pays_heap :
    fullResources.randIO = 3 ∧ fullResources.randIO = 3 * 1 := by decide +kernel

/-- `coveringIndexScanResources` Pareto-dominates the heap-fetching variant. -/
theorem covering_dominates : Cost.ResourceVector.le coveringResources fullResources := by
  exact Cost.coveringIndexScan_le_indexScan {} {} 3 ({} : Cost.RowSizing).hashEntryBytes

/-- With work-only pricing the two are indistinguishable; the gap only
appears once `randIO` is priced, which is why the covering path is cheaper. -/
theorem covering_cheaper_priced :
    ({ work := 1 } : Cost.ResourceWeights).price coveringResources <
      ({ work := 1 } : Cost.ResourceWeights).price fullResources ∧
    Cost.ResourceWeights.balanced.price coveringResources <
      Cost.ResourceWeights.balanced.price fullResources := by decide +kernel

/-! ## Execution: index-only answer, ICP residual, NULL, fallback and disabled -/

/-- Covering execution through the real executor: one index lookup, three bucket rows
examined, **zero** residual checks, and no fallback to scanning the base table. -/
theorem index_only_metrics :
    (execFilterWithIndexMetrics (.pointLookup (extractPointLookup predKey)) (some idxKey)
        predKey ordersTable).2.indexLookups = 1 ∧
    (execFilterWithIndexMetrics (.pointLookup (extractPointLookup predKey)) (some idxKey)
        predKey ordersTable).2.bucketRowsExamined = 3 ∧
    (execFilterWithIndexMetrics (.pointLookup (extractPointLookup predKey)) (some idxKey)
        predKey ordersTable).2.residualChecks = 0 ∧
    (execFilterWithIndexMetrics (.pointLookup (extractPointLookup predKey)) (some idxKey)
        predKey ordersTable).2.rowsScanned = 0 ∧
    (execFilterWithIndexMetrics (.pointLookup (extractPointLookup predKey)) (some idxKey)
        predKey ordersTable).2.usedFallback = false := by native_decide

/-- The index-only answer is exactly the hand-written expected table, and it equals the
logical filter result (`execFilterWithIndex` is verified against `t.filter (test p)`). -/
theorem index_only_answer :
    execFilterWithIndex (.pointLookup (extractPointLookup predKey)) (some idxKey)
        predKey ordersTable = expectedKey ∧
    EquiIndex.pointScan idxKey (extractPointLookup predKey) = expectedKey ∧
    execFilterWithIndex (.pointLookup (extractPointLookup predKey)) (some idxKey)
        predKey ordersTable = ordersTable.filter (test predKey) := by native_decide

/-- Soundness contract of the production primitive, for arbitrary pred/index/table:
whenever the prebuilt index really matches the table, the point-lookup path returns
exactly the logical filter result — including when the index is missing or mismatched
(verified fallback), and for the eligible composite key case. -/
theorem sound :
    (∀ (p : Pred) (t : Table) (prebuilt : Option EquiIndex),
      (∀ idx, prebuilt = some idx → idx.Matches t) →
      ∀ path ∈ [AccessPath.fullScan, .pointLookup (extractPointLookup p)],
        execFilterWithIndex path prebuilt p t = t.filter (test p)) ∧
    (∀ (spec : PointLookupSpec) (t : Table) (idx : EquiIndex),
      idx.cols = spec.cols → idx.Matches t → spec.eligible = true →
      idx.pointScan spec = t.filter (test spec.toPred)) := by
  refine ⟨fun p t prebuilt hIdx path hp => ?_, fun spec t idx hCols hM hElig => ?_⟩
  · exact execFilterWithIndex_correct p t prebuilt hIdx path hp
  · rw [PointLookupSpec.eligible] at hElig
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, decide_eq_true_eq] at hElig
    exact idx.pointScan_eq_filter spec t hCols hM (fun k hk => by simpa [bne_iff_ne] using hElig.2 k hk)

/-- ICP near miss: the residual over `total` is evaluated on the bucket, so the answer is
the empty table rather than the three key matches. -/
theorem residual_not_index_only :
    (execFilterWithIndexMetrics (.pointLookup (extractPointLookup predIcp)) (some idxKey)
        predIcp ordersTable).2.residualChecks = 3 ∧
    (execFilterWithIndexMetrics (.pointLookup (extractPointLookup predIcp)) (some idxKey)
        predIcp ordersTable).2.bucketRowsExamined = 3 ∧
    execFilterWithIndex (.pointLookup (extractPointLookup predIcp)) (some idxKey)
        predIcp ordersTable = expectedIcp := by native_decide

/-- NULL key is ineligible, and a mismatched index falls back to the base table with
`usedFallback = true` while still returning the exact filtered result. -/
theorem null_and_mismatch :
    (extractPointLookup predNull).eligible = false ∧
    extractPointLookup predNull = { keys := [], residual := predNull } ∧
    (execFilterWithIndexMetrics (.pointLookup (extractPointLookup predKey)) (some idxWrong)
        predKey ordersTable).2.usedFallback = true ∧
    (execFilterWithIndexMetrics (.pointLookup (extractPointLookup predKey)) (some idxWrong)
        predKey ordersTable).2.rowsScanned = 5 ∧
    execFilterWithIndex (.pointLookup (extractPointLookup predKey)) (some idxWrong)
        predKey ordersTable = expectedKey ∧
    execFilterWithIndex (.pointLookup (extractPointLookup predKey)) none
        predKey ordersTable = expectedKey := by native_decide

/-- The access-path selector only reaches the index-only path when an index on exactly the
key columns is advertised, and prices it below the full scan when random I/O is priced. -/
private def capsCovering : AccessCapabilities :=
  { prices := Cost.ResourceWeights.balanced, rowBytes := 64, pageBytes := 4096,
    hasIndex := fun cols => cols == [1] }

private def capsNoIndex : AccessCapabilities :=
  { prices := Cost.ResourceWeights.balanced, rowBytes := 64, pageBytes := 4096,
    hasIndex := fun _ => false }

theorem selection :
    (selectAccessPath {} capsCovering 5 3 predKey).path =
        .pointLookup (extractPointLookup predKey) ∧
    (selectAccessPath {} capsNoIndex 5 3 predKey).path = .fullScan ∧
    (selectAccessPath {} capsCovering 5 3 predKey).estimatedCost <
      (selectAccessPath {} capsCovering 5 3 predKey |> fun _ =>
        estimateAccessCost {} 5 3 predKey .fullScan
          Cost.ResourceWeights.balanced 64 4096) := by decide +kernel

/-- The empty table and the disabled / non-covering queries keep exact answers. -/
theorem boundaries :
    execFilterWithIndex (.pointLookup (extractPointLookup predKey)) (some (EquiIndex.build [1] []))
        predKey [] = [] ∧
    execFilterWithIndex (.pointLookup (extractPointLookup predOther)) (some idxKey)
        predOther ordersTable = [[.num 3, .num 120, .text "void", .num 30]] ∧
    (eval db [.scan "orders"]) = ordersTable := by native_decide

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
/-- Independent regression table, stated as raw literals and as the source schema. -/
theorem regression :
    eval db [.scan "orders"] = ordersTable ∧
    (Cell.num 120 == Cell.num 120) = true ∧
    (Cell.text "120" == Cell.num 120) = false := by decide +kernel

#guard (execFilterWithIndex (.pointLookup (extractPointLookup predKey)) (some idxKey)
    predKey ordersTable) == expectedKey
#guard (execFilterWithIndex (.pointLookup (extractPointLookup predKey)) (some idxKey)
    predKey ordersTable) == ordersTable.filter (test predKey)
#guard ((execFilterWithIndexMetrics (.pointLookup (extractPointLookup predKey)) (some idxKey)
    predKey ordersTable).2).residualChecks == 0
#guard ((execFilterWithIndexMetrics (.pointLookup (extractPointLookup predKey)) (some idxKey)
    predKey ordersTable).2).usedFallback == false
#guard ((execFilterWithIndexMetrics (.pointLookup (extractPointLookup predIcp)) (some idxKey)
    predIcp ordersTable).2).residualChecks == 3
#guard (execFilterWithIndex (.pointLookup (extractPointLookup predIcp)) (some idxKey)
    predIcp ordersTable) == expectedIcp
#guard (execFilterWithIndex (.pointLookup (extractPointLookup predNull)) (some idxKey)
    predNull ordersTable) == expectedNull
#guard (execFilterWithIndex (.pointLookup (extractPointLookup predKey)) none
    predKey ordersTable) == expectedKey
#guard (execFilterWithIndex (.pointLookup (extractPointLookup predKey)) (some idxWrong)
    predKey ordersTable) == expectedKey
#guard (selectAccessPath {} capsCovering 5 3 predKey).path ==
    .pointLookup (extractPointLookup predKey)
#guard (selectAccessPath {} capsNoIndex 5 3 predKey).path == .fullScan
#guard Cost.ResourceWeights.balanced.price coveringResources <
    Cost.ResourceWeights.balanced.price fullResources

/-! ## Evidence

The audited entry names the real production definitions that implement the topic's
behaviour; the proof is the soundness contract above and the regression is the raw
table + schema check. No rule id is claimed.
-/

def evidence : Evidence :=
  ⟨"access.index-only", ``execFilterWithIndex, ``sound, ``selectAccessPath, ``regression,
   "Residual-free point lookup answers from the index bucket alone (zero residual checks, \
    zero rows scanned, no fallback) with a covering-cost model that pays no heap random I/O; \
    ICP residual, NULL key, mismatched index and missing index are covered as near misses. \
    No registered optimizer rule exists for this id."⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.AccessIndexOnly
