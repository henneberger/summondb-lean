import SummonDB.Rules.Access.Exclusion
import SummonDB.Tests.Integration.Harness

namespace SummonDB.Tests.Integration
open DAG

private def partLow : Node := .values [.number] [[1], [2], [3]]
private def partMid : Node := .values [.number] [[10], [15], [20]]
private def partHigh : Node := .values [.number] [[30], [35], [40]]
private def partNullable : Node := .values [.number] [[.null], [10], [20]]
private def partSingleton : Node := .values [.number] [[5], [5]]
private def deadNode : Node := .values [] []

private def midRangePred : Pred :=
  .and (.gt (.col 0) (.lit 12)) (.gt (.lit 25) (.col 0))

/-- Composite 3-branch `UNION ALL` of `VALUES` partitions:
- `partLow` (`[1..3]`) excluded by `col 0 > 12`
- `partHigh` (`[30..40]`) excluded by `25 > col 0`
- `partMid` (`[10..20]`) survives without executing the full filter. -/
private def compositeUnionGraph : Graph :=
  [.filter midRangePred 0,
   .union true 0 3,
   .union true 0 1,
   partLow,
   partMid,
   partHigh]

/-- Primary witness for `access.constraint-exclusion` (composite branch pruning). -/
def ExclusionWitness : Witness :=
  {id := "access.constraint-exclusion", graph := compositeUnionGraph}

private def defaultSources : Schemas := fun _ => some [.number]

private def offersOf (g : Graph) (sources : Schemas := defaultSources) (roots : List Nat := [0]) :
    Option (MultiRoot × List MultiRoot) := do
  let m : MultiRoot := ⟨g, roots⟩
  let p ← CertifiedPlan.check sources m
  return (m, (ExclusionTopicRule.offer p.val).map (·.output.dag))

private def hasChangedOffer (g : Graph) (check : Graph → Bool) (db : DB := Tests.db)
    (sources : Schemas := defaultSources) : Bool :=
  match offersOf g sources with
  | none => false
  | some (m, alts) =>
      alts.any fun out =>
        out != m &&
        check out.graph &&
        out.eval db == m.eval db &&
        out.validate sources == m.validate sources

private def hasNoOffer (g : Graph) (sources : Schemas := defaultSources) : Bool :=
  match offersOf g sources with
  | none => false
  | some (_, alts) => alts.isEmpty

-- Rule metadata checks
#guard ExclusionTopicRule.id == "access.constraint-exclusion"
#guard ExclusionTopicRule.family == "access"
#guard ExclusionTopicRule.phases == [.explore]
#guard ExclusionTopicRule.priority == 45

-- 1. Primary witness: composite 3-branch UNION ALL prunes both impossible branches
--    (`partLow`, `partHigh`, and both `union` nodes become dead; only `filter` over `partMid` remains)
#guard hasChangedOffer ExclusionWitness.graph fun g =>
  g == [.filter midRangePred 3, deadNode, deadNode, deadNode, partMid, deadNode]

-- Verify exact evaluation of primary witness
#guard eval Tests.db ExclusionWitness.graph == [[15], [20]]

-- Verify `access.values-filter` does NOT overlap with composite UNION witness
#guard Id.run do
  let some r := standardRules.find? (·.id == "access.values-filter") | return false
  let some p := CertifiedPlan.check defaultSources (.single ExclusionWitness.graph) | return false
  return (r.offer p.val).isEmpty

-- 2. Partial composite pruning: 2 of 3 branches survive (`col 0 > 12` prunes only `partLow`)
private def partialPruneGraph : Graph :=
  [.filter (.gt (.col 0) (.lit 12)) 0,
   .union true 0 3,
   .union true 0 1,
   partLow,
   partMid,
   partHigh]

#guard hasChangedOffer partialPruneGraph fun g =>
  !g.contains partLow && g.contains partMid && g.contains partHigh &&
  (g.head? == some (.filter (.gt (.col 0) (.lit 12)) 0))

-- 3. All branches excluded across UNION ALL despite merged range [1..40] covering 25
private def allBranchesExcludedGraph : Graph :=
  [.filter (.eq (.col 0) (.lit 25)) 0,
   .union true 0 3,
   .union true 0 1,
   partLow,
   partMid,
   partHigh]

#guard hasChangedOffer allBranchesExcludedGraph fun g =>
  g.head? == some (.values [.number] [])

-- 4. Direct VALUES child excluded by min/max constraint (without row-by-row filtering)
private def directValuesExcludedGraph : Graph :=
  [.filter (.gt (.col 0) (.lit 100)) 0, partLow]

#guard hasChangedOffer directValuesExcludedGraph fun g =>
  g == [.values [.number] [], deadNode]

-- 5. UNION DISTINCT (`union false`): single impossible branch replaced by empty VALUES,
--    preserving deduplication on the surviving branch
private def unionDistinctSinglePruneGraph : Graph :=
  [.filter (.gt (.col 0) (.lit 10)) 0,
   .union false 0 1,
   partLow,
   .values [.number] [[15], [15], [20]]]

#guard hasChangedOffer unionDistinctSinglePruneGraph fun g =>
  !g.contains partLow &&
  g.contains (.values [.number] [[15], [15], [20]]) &&
  eval Tests.db g == [[15], [20]]

-- 6. UNION DISTINCT (`union false`): both branches excluded collapses to empty VALUES
private def unionDistinctBothExcludedGraph : Graph :=
  [.filter (.eq (.col 0) (.lit 25)) 0,
   .union false 0 1,
   partLow,
   partMid]

#guard hasChangedOffer unionDistinctBothExcludedGraph fun g =>
  g.head? == some (.values [.number] [])

-- 7. Negated range predicate (`NOT (col 0 > 5)` i.e. `col 0 ≤ 5`) excludes `[10..20]`
private def negGtExcludedGraph : Graph :=
  [.filter (.neg (.gt (.col 0) (.lit 5))) 0, partMid]

#guard hasChangedOffer negGtExcludedGraph fun g =>
  g.head? == some (.values [.number] [])

-- 8. Negated equality on singleton VALUES (`NOT (col 0 = 5)` on `[[5], [5]]`)
private def negEqSingletonGraph : Graph :=
  [.filter (.neg (.eq (.col 0) (.lit 5))) 0, partSingleton]

#guard hasChangedOffer negEqSingletonGraph fun g =>
  g.head? == some (.values [.number] [])

-- 9. Non-null `IS NULL` exclusion on certified non-null VALUES branch
private def isNullNonNullGraph : Graph :=
  [.filter (.isNull (.col 0)) 0, partLow]

#guard hasChangedOffer isNullNonNullGraph fun g =>
  g.head? == some (.values [.number] [])

-- 10. Boundary equality: `col 0 > 3` on `[1..3]` IS excluded (max 3 ≤ 3)
private def boundaryGtExcludedGraph : Graph :=
  [.filter (.gt (.col 0) (.lit 3)) 0, partLow]

#guard hasChangedOffer boundaryGtExcludedGraph fun g =>
  g.head? == some (.values [.number] [])

/-! ## Negative Controls (must NOT produce any offer) -/

-- N1. All UNION branches overlap predicate (`col 0 > 2` matches both `partLow` and `partMid`)
private def overlappingUnionGraph : Graph :=
  [.filter (.gt (.col 0) (.lit 2)) 0,
   .union true 0 1,
   partLow,
   partMid]

#guard hasNoOffer overlappingUnionGraph

-- N2. Unconstrained base table scan: no min/max bounds available
private def unconstrainedScanGraph : Graph :=
  [.filter (.gt (.col 0) (.lit 100)) 0, .scan "t"]

#guard hasNoOffer unconstrainedScanGraph

-- N3. Direct VALUES child where predicate falls inside [min, max]:
--     constraint exclusion must NOT fold/execute the filter (that belongs to `access.values-filter`)
private def directValuesInRangeGraph : Graph :=
  [.filter (.eq (.col 0) (.lit 2)) 0, partLow]

#guard hasNoOffer directValuesInRangeGraph

-- N4. Nullable VALUES branch under `IS NULL`: `hasNull = true`, cannot exclude
private def nullableIsNullGraph : Graph :=
  [.filter (.isNull (.col 0)) 0, partNullable]

#guard hasNoOffer nullableIsNullGraph

-- N5. Boundary check: `NOT (col 0 > 10)` (`col 0 ≤ 10`) on `[10..20]` is satisfiable at `10`
private def boundaryNegGtSatisfiableGraph : Graph :=
  [.filter (.neg (.gt (.col 0) (.lit 10))) 0, partMid]

#guard hasNoOffer boundaryNegGtSatisfiableGraph

-- N6. UNION DISTINCT with an already-empty excluded branch must not loop
private def unionDistinctAlreadyEmptyGraph : Graph :=
  [.filter (.gt (.col 0) (.lit 10)) 0,
   .union false 0 1,
   .values [.number] [],
   partMid]

#guard hasNoOffer unionDistinctAlreadyEmptyGraph

end SummonDB.Tests.Integration
