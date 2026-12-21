import SummonDB.Physical.Access.IndexScan
import SummonDB.Rules.Access.Registry

/-!
# `access.index-scan` — index scan / seek choice

Production primitive: the cost-based access-path selector
`SummonDB.Physical.selectAccessPath` with `ResourceWeights` pricing
(`Cost.ResourceWeights`), plus the verified execution / fallback path
`execFilterWithIndex` and its instrumented variant
`execFilterWithIndexMetrics`.

-- GAP: there is NO registered optimizer rule with the id `access.index-scan`.
--      `SummonDB.DAG.accessRules` only contains `access.values-filter` and
--      `access.prewhere-split`, and the physical/access registries contain no
--      access-path rule at all. The access-path choice here is a *cost model*
--      (`selectAccessPath`) consumed by `runNodeExt` / `ExtPolicy.indexFilter`,
--      not a DAG rewrite, so no `Evidence` entry is emitted for this topic.
-/

namespace SummonDB.Tests.Coverage.AccessIndexScan

open SummonDB.DAG SummonDB.Physical SummonDB.Cost

/-! ## Fixtures -/

/-- Two-column source table with duplicates and NULLs. -/
private def tbl : Table :=
  [[5, 2], [5, 9], [7, 2], [.null, 2], [5, .null]]

/-- Sargable composite-prefix equality with a residual conjunct (ICP). -/
private def p : Pred := .and (.eq (.col 0) (.lit 5)) (.gt (.lit 9) (.col 1))

private def spec : PointLookupSpec := extractPointLookup p

/-- An index on the composite prefix `(col 0, col 1)`. -/
private def idx : EquiIndex := EquiIndex.build [0] tbl

private def caps : AccessCapabilities :=
  { prices := { work := 1 }
    rowBytes := 64
    pageBytes := 4096
    hasIndex := fun cols => cols == [0] }

private def scanCostLegacy : Nat :=
  estimateAccessCost {} 1000 2 p .fullScan { work := 1 } 64 4096

private def idxCostLegacy : Nat :=
  estimateAccessCost {} 1000 2 p (.pointLookup spec) { work := 1 } 64 4096

/-! ## Explicit expected behaviour of the selector -/

/-- Under work-only pricing the seek is chosen and is strictly cheaper than a full scan. -/
private def chosenExact : AccessCandidate := selectAccessPath {} caps 1000 2 p
/-- High `randIO` price makes the sequential scan win (price reversal). -/
private def chosenScan : AccessCandidate :=
  selectAccessPath {} { caps with prices := { randIO := 100000, seqIO := 1 } } 1000 2 p
/-- No index available on the key prefix ⇒ full scan. -/
private def chosenMissing : AccessCandidate :=
  selectAccessPath {} { caps with hasIndex := fun _ => false } 1000 2 p
/-- `col = NULL` is not sargable (SQL 3VL) ⇒ full scan even with an index present. -/
private def chosenNullLit : AccessCandidate :=
  selectAccessPath {} { hasIndex := fun _ => true } 1000 2 (.eq (.col 0) (.lit .null))
/-- Non-sargable predicate `f(col)` form (`col 0 = col 1`) ⇒ no index key ⇒ full scan. -/
private def chosenNotSargable : AccessCandidate :=
  selectAccessPath {} { hasIndex := fun _ => true } 1000 2 (.eq (.col 0) (.col 1))

/-- Expected seek result: the single probe bucket, residual-filtered. -/
private def expected : Table := [[5, 2]]

/-! ## Registration / production facts -/

/-- The topic id is *not* a registered rule id: `accessRules` contains only the two
    value/prewhere rules, and `access.index-scan` is absent from every registry fragment
    reachable here. This is the honest negative fact the old test got wrong. -/
theorem not_a_registered_rule :
    "access.index-scan" ∉ (accessRules.map (·.id)) ∧
    accessRules.map (·.id) = ["access.values-filter", "access.prewhere-split"] := by
  decide +kernel

/-- The real registration point of the chosen access path is `ExtPolicy.indexFilter`,
    reachable from `eligibleDecisions` for a sargable filter. -/
theorem filter_is_index_eligible :
    (extractPointLookup p).eligible = true ∧
    (extractPointLookup p).cols = [0] := by
  decide +kernel

/-! ## Point-lookup soundness against `List.filter (test p)` -/

set_option maxHeartbeats 1000000 in
theorem point_lookup_sound (q : Pred) (t : Table) :
    (extractPointLookup q).eligible = true →
    (EquiIndex.build (extractPointLookup q).cols t).pointScan (extractPointLookup q)
      = t.filter (test q) := by
  intro _
  exact EquiIndex.pointScan_extract_eq_filter
    (EquiIndex.build (extractPointLookup q).cols t) q t rfl
    (EquiIndex.build_matches (extractPointLookup q).cols t)

theorem point_lookup_sound_self :
    (EquiIndex.build [0] tbl).pointScan spec = tbl.filter (test p) :=
  EquiIndex.pointScan_extract_eq_filter (EquiIndex.build [0] tbl) p tbl rfl
    (EquiIndex.build_matches [0] tbl)

/-! ## Selector optimality (cost) -/

set_option maxHeartbeats 1000000 in
theorem selection_sound (w : Weights) (c : AccessCapabilities) (n k : Nat) (q : Pred) :
    (selectAccessPath w c n k q).estimatedCost ≤
      estimateAccessCost w n k q .fullScan c.prices c.rowBytes c.pageBytes ∧
    (((extractPointLookup q).eligible && c.hasIndex (extractPointLookup q).cols) = true →
      (selectAccessPath w c n k q).estimatedCost ≤
        estimateAccessCost w n k q (.pointLookup (extractPointLookup q))
          c.prices c.rowBytes c.pageBytes) :=
  selectAccessPath_optimal w c n k q

/-! ## Verified execution with fallback -/

set_option maxHeartbeats 1000000 in
theorem exec_sound (path : AccessPath) (prebuilt : Option EquiIndex) (q : Pred) (t : Table)
    (hIdx : ∀ i, prebuilt = some i → i.Matches t)
    (hp : path ∈ [.fullScan, .pointLookup (extractPointLookup q)]) :
    execFilterWithIndex path prebuilt q t = t.filter (test q) :=
  execFilterWithIndex_correct q t prebuilt hIdx path hp

/-! ## Concrete expected tables / costs -/

set_option maxHeartbeats 2000000 in
theorem concrete_regression :
    -- positive: seek selected under work-only pricing and strictly cheaper than a scan
    chosenExact.path = .pointLookup spec ∧
    chosenExact.estimatedCost < scanCostLegacy ∧
    chosenExact.estimatedCost = idxCostLegacy ∧
    -- price reversal: high randIO prefers the sequential scan, at exactly scan cost
    chosenScan.path = .fullScan ∧
    chosenScan.estimatedCost = estimateAccessCost {} 1000 2 p .fullScan { randIO := 100000, seqIO := 1 } 64 4096 ∧
    -- negative boundaries
    chosenMissing.path = .fullScan ∧
    chosenNullLit.path = .fullScan ∧
    chosenNotSargable.path = .fullScan ∧
    -- expected output table, independently spelled out
    tbl.filter (test p) = expected ∧
    -- empty data: full scan wins or ties when n = 0
    (selectAccessPath {} caps 0 0 p).path = .fullScan := by
  decide +kernel

/-! ## `#guard` checks (independent of the `decide` proofs above) -/

#guard chosenExact.path == .pointLookup spec
#guard chosenExact.estimatedCost < scanCostLegacy
#guard chosenScan.path == .fullScan
#guard chosenMissing.path == .fullScan
#guard chosenNullLit.path == .fullScan
#guard chosenNotSargable.path == .fullScan
#guard idx.lookup spec.vals == [[5, 2], [5, 9], [5, .null]]
#guard idx.pointScan spec == expected
#guard tbl.filter (test p) == expected
#guard execFilterWithIndex chosenExact.path (some idx) p tbl == expected
#guard execFilterWithIndex chosenScan.path (some idx) p tbl == expected
#guard execFilterWithIndex chosenExact.path none p tbl == expected
#guard execFilterWithIndex chosenScan.path (some idx) (.eq (.col 0) (.lit 7)) tbl
    == tbl.filter (test (.eq (.col 0) (.lit 7)))
#guard (extractPointLookup (.eq (.col 0) (.lit .null))).eligible == false
#guard (extractPointLookup (.eq (.col 0) (.col 1))).eligible == false
#guard (extractPointLookup p).cols == [0]
-- empty input table: seek on an empty index yields the empty table
#guard (EquiIndex.build [0] ([] : Table) |>.pointScan spec) == []
-- duplicating rows: probe preserves bag duplicates in bucket order
#guard (EquiIndex.build [0] [[5, 2], [5, 2]]).pointScan spec == [[5, 2], [5, 2]]
-- boundary: residual excludes the equal-bound row (strict `<`)
#guard (EquiIndex.build [0] [[5, 9]]).pointScan spec == []
-- boundary: NULL in the rejected key column never enters the bucket
#guard (EquiIndex.build [0] [[.null, 2]]).pointScan spec == []

/-! ## Instrumented metrics: the seek does *not* scan the table -/

private def seekMetrics :=
  execFilterWithIndexMetrics (.pointLookup spec) (some (EquiIndex.build [0] tbl)) p tbl

private def fallbackMetrics :=
  execFilterWithIndexMetrics (.pointLookup spec) none p tbl

private def wrongColsIdx : EquiIndex := EquiIndex.build [1] tbl

private def mismatchMetrics :=
  execFilterWithIndexMetrics (.pointLookup spec) (some wrongColsIdx) p tbl

#guard seekMetrics.1 == expected
#guard seekMetrics.2.indexLookups == 1
#guard seekMetrics.2.bucketRowsExamined == 3  -- only the (5, ·) bucket
#guard seekMetrics.2.residualChecks == 3
#guard seekMetrics.2.rowsScanned == 0
#guard seekMetrics.2.rowsEmitted == 1
#guard seekMetrics.2.usedFallback == false
#guard fallbackMetrics.1 == expected
#guard fallbackMetrics.2.usedFallback == true
#guard fallbackMetrics.2.rowsScanned == tbl.length
#guard mismatchMetrics.1 == expected
#guard mismatchMetrics.2.usedFallback == true

end SummonDB.Tests.Coverage.AccessIndexScan
