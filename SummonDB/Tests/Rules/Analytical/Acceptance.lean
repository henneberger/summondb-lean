import SummonDB.Tests.Driver
import SummonDB.Rules.Sort.Limit
import SummonDB.Rules.Sort.Registry
import SummonDB.Rules.Aggregate.Registry
import SummonDB.Rules.SetOperation.Registry
import SummonDB.Rules.Window.Registry
import SummonDB.Rules.Materialization.Share
import SummonDB.Statistics.Collection

namespace SummonDB.Tests.Rules.Analytical.Acceptance
open SummonDB
open SummonDB.DAG

private def rowSchema : Schema := [.number, .scalar .text]

private def sources : Schemas := fun
  | "items" => some rowSchema
  | "nums" => some [.number]
  | _ => none

private def itemsTable : Table :=
  [ [10, .text "a"]
  , [20, .text "b"]
  , [20, .text "b"]
  , [.null, .text "c"]
  , [50, .text "d"]
  , [60, .text "e"]
  , [70, .text "f"] ]

private def db : DB := fun
  | "items" => itemsTable
  | "nums" => [[3], [2], [1]]
  | _ => []

private def stats : Stats := { rows := fun _ => 100, selectivity := fun _ => 1000 }
private def score : Graph → Nat := DAG.cost stats {}
private def opt : Optimizer := { stats := stats, registry := fixtureRegistry [composeLimits] (by decide) }
private def optWithShare : Optimizer := { stats := stats, registry := fixtureRegistry [composeLimits, share] (by decide) }

-- ============================================================================
-- 1. Pure combinator checks (bounded, unbounded, zero, offset >= fetch, assoc)
-- ============================================================================

#guard composeLimit 1 (some 5) 2 (some 2) == (3, some 2)
#guard composeLimit 1 (some 5) 2 (some 10) == (3, some 3)
#guard composeLimit 1 (some 5) 0 (some 5) == (1, some 5)
#guard composeLimit 2 none 3 none == (5, none)
#guard composeLimit 0 none 0 none == (0, none)
#guard composeLimit 2 none 3 (some 4) == (5, some 4)
#guard composeLimit 2 (some 5) 3 none == (5, some 2)
#guard composeLimit 2 (some 5) 5 none == (0, some 0)
#guard composeLimit 2 (some 5) 8 (some 4) == (0, some 0)
#guard composeLimit 2 (some 0) 3 (some 4) == (0, some 0)
#guard composeLimit 2 (some 5) 3 (some 0) == (0, some 0)
#guard composeLimit 2 none 3 (some 0) == (0, some 0)
#guard composeLimit 2 (some 0) 3 none == (0, some 0)

-- ============================================================================
-- 2. Positive single-chain composition, zero, unbounded, identity, multi-level
-- ============================================================================

-- Bounded + bounded (outer tighter)
private def boundedOuterTighter : Graph :=
  [.sort [] 2 (some 2) 0, .sort [] 1 (some 5) 0, .scan "items"]

#guard step composeLimits boundedOuterTighter ==
  [.sort [] 3 (some 2) 1, .values [] [], .scan "items"]
#guard eval db (step composeLimits boundedOuterTighter) == eval db boundedOuterTighter
#guard eval db boundedOuterTighter == [[.null, .text "c"], [50, .text "d"]]
#guard validate sources (step composeLimits boundedOuterTighter) == some rowSchema
#guard score (step composeLimits boundedOuterTighter) < score boundedOuterTighter
#guard step composeLimits (step composeLimits boundedOuterTighter) ==
  step composeLimits boundedOuterTighter

-- Bounded + bounded (inner tighter)
private def boundedInnerTighter : Graph :=
  [.sort [] 1 (some 10) 0, .sort [] 2 (some 3) 0, .scan "items"]

#guard step composeLimits boundedInnerTighter ==
  [.sort [] 3 (some 2) 1, .values [] [], .scan "items"]
#guard eval db (step composeLimits boundedInnerTighter) == eval db boundedInnerTighter
#guard eval db boundedInnerTighter == [[.null, .text "c"], [50, .text "d"]]
#guard validate sources (step composeLimits boundedInnerTighter) == some rowSchema

-- Unbounded + unbounded offsets
private def unboundedBoth : Graph :=
  [.sort [] 2 none 0, .sort [] 3 none 0, .scan "items"]

#guard step composeLimits unboundedBoth ==
  [.sort [] 5 none 1, .values [] [], .scan "items"]
#guard eval db (step composeLimits unboundedBoth) == eval db unboundedBoth
#guard eval db unboundedBoth == [[60, .text "e"], [70, .text "f"]]
#guard validate sources (step composeLimits unboundedBoth) == some rowSchema
#guard score (step composeLimits unboundedBoth) < score unboundedBoth

-- Unbounded inner + bounded outer
private def unboundedInner : Graph :=
  [.sort [] 1 (some 3) 0, .sort [] 2 none 0, .scan "items"]

#guard step composeLimits unboundedInner ==
  [.sort [] 3 (some 3) 1, .values [] [], .scan "items"]
#guard eval db (step composeLimits unboundedInner) == eval db unboundedInner
#guard validate sources (step composeLimits unboundedInner) == some rowSchema

-- Bounded inner + unbounded outer
private def unboundedOuter : Graph :=
  [.sort [] 2 none 0, .sort [] 1 (some 4) 0, .scan "items"]

#guard step composeLimits unboundedOuter ==
  [.sort [] 3 (some 2) 1, .values [] [], .scan "items"]
#guard eval db (step composeLimits unboundedOuter) == eval db unboundedOuter
#guard eval db unboundedOuter == [[.null, .text "c"], [50, .text "d"]]
#guard validate sources (step composeLimits unboundedOuter) == some rowSchema

-- Identity unordered limit (.sort [] 0 none) bypassed cleanly
private def identitySingle : Graph :=
  [.sort [] 0 none 0, .scan "items"]
private def identityDouble : Graph :=
  [.sort [] 0 none 0, .sort [] 0 none 0, .scan "items"]
private def identityUnderLimit : Graph :=
  [.sort [] 1 (some 2) 0, .sort [] 0 none 0, .scan "items"]
private def identityOverLimit : Graph :=
  [.sort [] 0 none 0, .sort [] 1 (some 2) 0, .scan "items"]

#guard step composeLimits identitySingle == [.scan "items"]
#guard step composeLimits identityDouble == [.scan "items"]
#guard step composeLimits identityUnderLimit == [.sort [] 1 (some 2) 0, .scan "items"]
#guard step composeLimits identityOverLimit == [.sort [] 1 (some 2) 0, .scan "items"]
#guard validate sources (step composeLimits identitySingle) == some rowSchema
#guard score (step composeLimits identitySingle) < score identitySingle

-- Redundant outer bound bypassed directly to inner without leaving a dead slot
private def redundantOuter : Graph :=
  [.sort [] 0 (some 10) 0, .sort [] 2 (some 4) 0, .scan "items"]

#guard step composeLimits redundantOuter == [.sort [] 2 (some 4) 0, .scan "items"]
#guard eval db (step composeLimits redundantOuter) == eval db redundantOuter
#guard validate sources (step composeLimits redundantOuter) == some rowSchema
#guard score (step composeLimits redundantOuter) < score redundantOuter

-- Zero fetch & offset-exceeds-fetch cases (preserving non-empty schema!)
private def outerZeroFetch : Graph :=
  [.sort [] 3 (some 0) 0, .sort [] 1 (some 5) 0, .scan "items"]
private def innerZeroFetch : Graph :=
  [.sort [] 2 none 0, .sort [] 3 (some 0) 0, .scan "items"]
private def offsetExceedsFetch : Graph :=
  [.sort [] 4 (some 2) 0, .sort [] 1 (some 3) 0, .scan "items"]
private def offsetEqualsFetch : Graph :=
  [.sort [] 3 none 0, .sort [] 2 (some 3) 0, .scan "items"]
private def standaloneZeroFetch : Graph :=
  [.sort [] 5 (some 0) 0, .scan "items"]

#guard step composeLimits outerZeroFetch ==
  [.sort [] 0 (some 0) 1, .values [] [], .scan "items"]
#guard eval db (step composeLimits outerZeroFetch) == []
#guard validate sources (step composeLimits outerZeroFetch) == some rowSchema

#guard step composeLimits innerZeroFetch ==
  [.sort [] 0 (some 0) 0, .scan "items"]
#guard eval db (step composeLimits innerZeroFetch) == []
#guard validate sources (step composeLimits innerZeroFetch) == some rowSchema

#guard step composeLimits offsetExceedsFetch ==
  [.sort [] 0 (some 0) 1, .values [] [], .scan "items"]
#guard eval db (step composeLimits offsetExceedsFetch) == []
#guard validate sources (step composeLimits offsetExceedsFetch) == some rowSchema

#guard step composeLimits offsetEqualsFetch ==
  [.sort [] 0 (some 0) 1, .values [] [], .scan "items"]
#guard eval db (step composeLimits offsetEqualsFetch) == []
#guard validate sources (step composeLimits offsetEqualsFetch) == some rowSchema

#guard step composeLimits standaloneZeroFetch ==
  [.sort [] 0 (some 0) 0, .scan "items"]
#guard eval db (step composeLimits standaloneZeroFetch) == []
#guard validate sources (step composeLimits standaloneZeroFetch) == some rowSchema
#guard step composeLimits (step composeLimits standaloneZeroFetch) ==
  step composeLimits standaloneZeroFetch

-- Multi-level chain (4 adjacent unordered limits collapsed in one pass)
private def fourChain : Graph :=
  [ .sort [] 1 (some 2) 0
  , .sort [] 1 (some 5) 0
  , .sort [] 0 none 0
  , .sort [] 1 none 0
  , .scan "items" ]

#guard step composeLimits fourChain ==
  [ .sort [] 3 (some 2) 2
  , .values [] []
  , .values [] []
  , .scan "items" ]
#guard eval db (step composeLimits fourChain) == eval db fourChain
#guard eval db fourChain == [[.null, .text "c"], [50, .text "d"]]
#guard validate sources (step composeLimits fourChain) == some rowSchema
#guard step composeLimits (step composeLimits fourChain) == step composeLimits fourChain

-- Empty input table and oversized offset edge cases
private def emptyInput : Graph :=
  [.sort [] 2 (some 3) 0, .sort [] 1 (some 4) 0, .values rowSchema []]
private def hugeOffset : Graph :=
  [.sort [] 50 (some 3) 0, .sort [] 20 none 0, .scan "items"]

#guard eval db (step composeLimits emptyInput) == []
#guard validate sources (step composeLimits emptyInput) == some rowSchema
#guard eval db (step composeLimits hugeOffset) == []
#guard validate sources (step composeLimits hugeOffset) == some rowSchema

-- ============================================================================
-- 3. Shared-consumer DAG cases
-- ============================================================================

-- Inner limit shared between an outer limit and a sibling consumer (union)
private def sharedInner : Graph :=
  [ .union true 0 1
  , .sort [] 2 (some 2) 0
  , .sort [] 1 (some 5) 0
  , .scan "items" ]

#guard step composeLimits sharedInner ==
  [ .union true 0 1
  , .sort [] 3 (some 2) 1
  , .sort [] 1 (some 5) 0
  , .scan "items" ]
#guard eval db (step composeLimits sharedInner) == eval db sharedInner
#guard validate sources (step composeLimits sharedInner) == some rowSchema
#guard valid (step composeLimits sharedInner)
#guard step composeLimits (step composeLimits sharedInner) == step composeLimits sharedInner

-- Inner limit shared by TWO distinct outer limits: both compose past inner, inner is pruned
private def sharedByTwoOuters : Graph :=
  [ .union true 0 1
  , .sort [] 2 (some 4) 1
  , .sort [] 1 (some 2) 0
  , .sort [] 1 (some 5) 0
  , .scan "items" ]

#guard step composeLimits sharedByTwoOuters ==
  [ .union true 0 1
  , .sort [] 3 (some 3) 2
  , .sort [] 2 (some 2) 1
  , .values [] []
  , .scan "items" ]
#guard eval db (step composeLimits sharedByTwoOuters) == eval db sharedByTwoOuters
#guard validate sources (step composeLimits sharedByTwoOuters) == some rowSchema
#guard score (step composeLimits sharedByTwoOuters) < score sharedByTwoOuters

-- Shared inner limit with redundant outer limit: bypasses and merges references automatically
private def sharedRedundantOuter : Graph :=
  [ .union true 0 1
  , .sort [] 0 (some 10) 0
  , .sort [] 1 (some 4) 0
  , .scan "items" ]

#guard step composeLimits sharedRedundantOuter ==
  [ .union true 0 0
  , .sort [] 1 (some 4) 0
  , .scan "items" ]
#guard eval db (step composeLimits sharedRedundantOuter) == eval db sharedRedundantOuter
#guard validate sources (step composeLimits sharedRedundantOuter) == some rowSchema
#guard score (step composeLimits sharedRedundantOuter) < score sharedRedundantOuter

-- Shared consumer referencing an identity limit
private def sharedIdentity : Graph :=
  [ .union true 0 1
  , .sort [] 0 none 0
  , .scan "items" ]

#guard step composeLimits sharedIdentity == [.union true 0 0, .scan "items"]
#guard eval db (step composeLimits sharedIdentity) == eval db sharedIdentity
#guard validate sources (step composeLimits sharedIdentity) == some rowSchema
#guard score (step composeLimits sharedIdentity) < score sharedIdentity

-- Shared inner limit where one branch exhausts inner fetch (zero) and sibling keeps inner rows
private def sharedZeroBranch : Graph :=
  [ .union true 0 1
  , .sort [] 5 (some 2) 0
  , .sort [] 1 (some 3) 0
  , .scan "items" ]

#guard step composeLimits sharedZeroBranch ==
  [ .union true 0 1
  , .sort [] 0 (some 0) 1
  , .sort [] 1 (some 3) 0
  , .scan "items" ]
#guard eval db (step composeLimits sharedZeroBranch) == eval db sharedZeroBranch
#guard eval db sharedZeroBranch == [[20, .text "b"], [20, .text "b"], [.null, .text "c"]]
#guard validate sources (step composeLimits sharedZeroBranch) == some rowSchema

-- Shared inner zero-fetch limit: deduplicates cleanly with share
private def sharedZeroBoth : Graph :=
  [ .union true 0 1
  , .sort [] 2 none 0
  , .sort [] 3 (some 0) 0
  , .scan "items" ]

#guard step composeLimits sharedZeroBoth ==
  [ .union true 0 0
  , .sort [] 0 (some 0) 0
  , .scan "items" ]
#guard eval db (step composeLimits sharedZeroBoth) == []
#guard validate sources (step composeLimits sharedZeroBoth) == some rowSchema

-- Checked optimizer integration (exact and bounded beam width)
#guard singletonPlan opt sources boundedOuterTighter ==
  some [.sort [] 3 (some 2) 1, .values [] [], .scan "items"]
#guard singletonPlan opt sources boundedOuterTighter (some 1) ==
  some [.sort [] 3 (some 2) 1, .values [] [], .scan "items"]
-- Under resource-based costing, retaining the shared inner limit (5 rows) avoids scanning
-- 100 rows twice, so the optimizer keeps `sharedByTwoOuters` over the duplicated-scan rewrite.
#guard singletonPlan opt sources sharedByTwoOuters == some sharedByTwoOuters
#guard opt.objective (.single sharedByTwoOuters) <
  opt.objective (.single (step composeLimits sharedByTwoOuters))
#guard singletonPlan optWithShare sources sharedZeroBranch ==
  singletonPlan opt sources sharedZeroBranch

-- ============================================================================
-- 4. Negative cases & semantic counterexamples
-- ============================================================================

private def asc0 : List SortKey := [{ col := 0 }]
private def desc0 : List SortKey := [{ col := 0, descending := true }]

-- Unordered limit over ordered sort is NOT rewritten (preserves ordered sort sharing boundary)
private def unorderedOverOrdered : Graph :=
  [.sort [] 1 (some 2) 0, .sort asc0 0 (some 4) 0, .scan "nums"]

#guard step composeLimits unorderedOverOrdered == unorderedOverOrdered
#guard eval db (step composeLimits unorderedOverOrdered) == [[2], [3]]
#guard validate sources (step composeLimits unorderedOverOrdered) == some [.number]

-- Ordered sort over unordered limit MUST NOT be composed (unsound counterexample!)
private def orderedOverUnordered : Graph :=
  [.sort asc0 0 (some 1) 0, .sort [] 0 (some 2) 0, .scan "nums"]
private def unsoundOrderedCompose : Graph :=
  [.sort asc0 0 (some 1) 0, .scan "nums"]

#guard step composeLimits orderedOverUnordered == orderedOverUnordered
#guard eval db orderedOverUnordered == [[2]]
#guard eval db unsoundOrderedCompose == [[1]]
#guard eval db orderedOverUnordered != eval db unsoundOrderedCompose

-- Ordered sort with offset 0 and unbounded fetch MUST NOT be bypassed
private def orderedIdentityOffsets : Graph :=
  [.sort asc0 0 none 0, .scan "nums"]

#guard step composeLimits orderedIdentityOffsets == orderedIdentityOffsets
#guard eval db orderedIdentityOffsets == [[1], [2], [3]]
#guard eval db orderedIdentityOffsets != eval db [.scan "nums"]

-- Adjacent ordered sorts with different keys/directions are NOT composed
private def twoOrderedSorts : Graph :=
  [.sort desc0 0 (some 2) 0, .sort asc0 0 (some 3) 0, .scan "nums"]

#guard step composeLimits twoOrderedSorts == twoOrderedSorts

-- Non-adjacent unordered limits separated by a filter are NOT composed
private def separatedByFilter : Graph :=
  [ .sort [] 1 (some 2) 0
  , .filter (.gt (.col 0) (.lit 1)) 0
  , .sort [] 0 (some 3) 0
  , .scan "nums" ]

#guard step composeLimits separatedByFilter == separatedByFilter
#guard validate sources (step composeLimits separatedByFilter) == some [.number]

-- Invalid graph (dangling reference) safely retained by `step`
private def invalidGraph : Graph :=
  [.sort [] 1 (some 2) 0, .sort [] 1 (some 3) 5]

#guard !valid invalidGraph
#guard step composeLimits invalidGraph == invalidGraph

-- ============================================================================
-- 5. Universal theorem examples
-- ============================================================================

example (g : Graph) (db : DB) :
    eval db (step composeLimits g) = eval db g :=
  composeLimits_step_sound db g

example (srcs : Schemas) (g : Graph) (s : Schema) (h : validate srcs g = some s) :
    validate srcs (step composeLimits g) = some s :=
  composeLimits_step_validate srcs g s h

example (q : OptimizationRequest) (r : OptimizationResult opt q) :
    Refines (fun db => db.Conforms q.sources) .bag r.plan q.plan ∧ r.plan.validate q.sources = q.plan.validate q.sources :=
  ⟨r.sound, r.typed⟩

/-- Counterexample: composing an ordered outer limit with an unordered inner limit is unsound. -/
theorem ordered_over_unordered_unsound :
    ∃ (d : DB), eval d orderedOverUnordered ≠ eval d unsoundOrderedCompose := by
  have hne : (Cell.null : Cell) ≠ (1 : Cell) := by decide
  refine ⟨fun _ => [[.null], [.null], [1]], ?_⟩
  simp [eval, tables, tabulate, DAG.read, Node.exec, orderedOverUnordered, unsoundOrderedCompose,
    asc0, orderRows, limitRows, List.mergeSort, List.merge, compareRows, SortKey.compareRows,
    Row.atCol, hne]

-- ============================================================================
-- 6. Wave 10 Analytical Candidate Rules: Registry, Witnesses & Negative Controls
-- ============================================================================

private def analyticalCandidateRules : List Rule :=
  aggregateCandidateRules ++ setOpCandidateRules ++ sortCandidateRules ++ windowCandidateRules

private def analyticalRegistry : Registry :=
  (Registry.create analyticalCandidateRules).get (by decide)

def analyticalSources : Schemas := fun
  | "left" => some [.number, .scalar .text]
  | "right" => some [.number, .scalar .text]
  | "nums" => some [.number]
  | _ => none

def analyticalDB : DB := fun
  | "left" =>
      [ [10, .text "a"]
      , [20, .text "a"]
      , [.null, .text "b"]
      , [.null, .text "b"]
      , [10, .text "a"] ]
  | "right" =>
      [ [30, .text "a"]
      , [.null, .text "b"]
      , [40, .text "c"] ]
  | "nums" => [[3], [1], [2], [1], [.null]]
  | _ => []

private def emptyDB : DB := fun _ => []

-- 6a. Multi-partition partial aggregate algebra (including AVG via sum + non-null count)
private def p1 : Table := [[10, .text "a"], [.null, .text "a"]]
private def p2 : Table := [[.null, .text "b"]]
private def p3 : Table := [[20, .text "c"], [30, .text "c"]]

#guard AggState.finish (.avg (.col 0)) (AggState.combinePartitions (.avg (.col 0)) [p1, p2, p3]) ==
  some 20
#guard AggState.finish (.avg (.col 0)) (AggState.combinePartitions (.avg (.col 0)) [p2, []]) ==
  none
#guard AggState.finish (.sum (.col 0)) (AggState.combinePartitions (.sum (.col 0)) [p2, []]) ==
  none
#guard AggState.finish .count (AggState.combinePartitions .count [[], []]) == some 0
#guard AggState.finish (.min (.col 0)) (AggState.combinePartitions (.min (.col 0)) [p1, p2, p3]) ==
  some 10
#guard AggState.finish (.max (.col 0)) (AggState.combinePartitions (.max (.col 0)) [p1, p2, p3]) ==
  some 30

-- 6b. Positive changed-DAG witnesses for every candidate rule (for 00 integration)
private def aggCallWitness : Graph :=
  [ .aggregate
      { keys := [.col 1]
        calls := [ { fn := .min (.col 0), distinct := true, order := [{ col := 0 }] }
                 , { fn := .countExpr (.lit (.num 1)), order := [{ col := 0 }] } ] } 0
  , .scan "left" ]

private def aggReuseWitness : Graph :=
  [ .aggregate
      { keys := [.col 1]
        calls := [ { fn := .sum (.col 0) }, { fn := .sum (.col 0) }, { fn := .count } ] } 0
  , .scan "left" ]

private def aggConstKeyWitness : Graph :=
  [ .aggregate
      { keys := [.lit (.text "tag"), .col 1]
        calls := [{ fn := .sum (.col 0) }, { fn := .count }] } 0
  , .scan "left" ]

private def aggUnionPushdownWitness : Graph :=
  [ .aggregate
      { keys := [.col 1]
        calls := [ { fn := .count }
                 , { fn := .countExpr (.col 0) }
                 , { fn := .sum (.col 0) }
                 , { fn := .min (.col 0), distinct := true }
                 , { fn := .max (.col 0), filter := .gt (.col 0) (.lit 15) } ] } 0
  , .union true 0 1
  , .scan "left"
  , .scan "right" ]

private def setOpSimplifyWitness : Graph :=
  [ .union true 0 1, .values [.number, .scalar .text] [], .scan "left" ]

private def setOpDistinctAbsorbWitness : Graph :=
  [ .union false 0 1, .union false 0 1, .scan "left", .scan "right", .scan "left" ]

private def setOpToFilterWitness : Graph :=
  [ .intersect true 0 1
  , .filter (.gt (.col 0) (.lit 5)) 1
  , .filter (.gt (.col 0) (.lit 15)) 0
  , .scan "left" ]

private def setOpFilterPushWitness : Graph :=
  [ .filter (.gt (.col 0) (.lit 15)) 0, .minus false 0 1, .scan "left", .scan "right" ]

private def sortKeyReduceWitness : Graph :=
  [ .sort [{ col := 0 }, { col := 1 }, { col := 0, descending := true }] 0 none 0
  , .scan "left" ]

private def sortLimitPushdownWitness : Graph :=
  [ .sort [] 2 (some 2) 0, .union true 0 1, .scan "left", .scan "right" ]

private def winFrameOptWitness : Graph :=
  [ .window
      { partitionBy := [1]
        order := []
        functions := [ .aggregate { fn := .max (.col 0), distinct := true, order := [{ col := 0 }] }
                         (.range none (some 0)) ] } 0
  , .scan "left" ]

private def winMergeWitness : Graph :=
  [ .window { partitionBy := [], order := [], functions := [.rowNumber] } 0
  , .window { partitionBy := [], order := [], functions := [.aggregate { fn := .sum (.col 0) } (.rows none none)] } 0
  , .scan "left" ]

def candidateWitnesses : List (String × Graph) :=
  [ ("aggregate.call-simplify", aggCallWitness)
  , ("aggregate.reuse", aggReuseWitness)
  , ("aggregate.const-keys", aggConstKeyWitness)
  , ("aggregate.union-pushdown", aggUnionPushdownWitness)
  , ("setop.simplify", setOpSimplifyWitness)
  , ("setop.distinct-absorption", setOpDistinctAbsorbWitness)
  , ("setop.to-filter", setOpToFilterWitness)
  , ("setop.filter-pushdown", setOpFilterPushWitness)
  , ("sort.key-reduce", sortKeyReduceWitness)
  , ("sort.limit-pushdown", sortLimitPushdownWitness)
  , ("window.frame-optimize", winFrameOptWitness)
  , ("window.merge", winMergeWitness)
  , ("setop.join-distribute",
      [.join .inner (.eq (.col 0) (.col 2)) 0 1, .union true 0 1,
       .scan "left", .scan "right"])
  , ("setop.union-distinct",
      [.union false 0 1, .filter (.gt (.col 0) (.lit 15)) 1,
       .filter (.neg (.gt (.col 0) (.lit 15))) 0,
       .union false 0 1, .scan "left", .scan "right"])
  , ("sort.elim",
      [.sort [{col := 0}] 0 none 0, .union true 0 1,
       .values [.number] [[1],[1],[3]], .values [.number] [[3],[4]]])
  , ("agg.distinct-to-groupby",
      [.union false 0 1, .project [.col 0] 1, .project [.col 0] 1,
       .scan "left", .scan "right"])
  , ("agg.groupby-elim",
      [.aggregate (distinctGroup 1) 0, .union false 0 1,
       .project [.col 0] 1, .project [.col 0] 1, .scan "left", .scan "right"])
  , ("agg.two-phase",
      [.aggregate (globalGroup [.sum (.col 0)]) 0, .exchange .single 0,
       .union true 0 1, .scan "left", .scan "right"])
  , ("agg.scalar-aggregate-merge",
      [.join .inner (.const true) 0 1, .aggregate (globalGroup [.count]) 1,
       .aggregate {calls := [{fn := .sum (.col 0), filter := .gt (.col 0) (.lit 5)}]} 0, .scan "nums"])
  , ("agg.state-class-split",
      [.aggregate (globalGroup [.count, .max (.col 0)]) 0, .scan "nums"])
  , ("agg.minmax-index",
      [.aggregate (globalGroup [.count]) 0, .values [.number] [[1],[1],[.null]]])
  , ("agg.grouping-sets",
      [.aggregate {keys := [.col 1], sets := some [[0], [], [0]], calls := [{fn := .count}]} 0,
       .scan "left"])
  , ("sort.topk-repartition-pushdown",
      [.sort [{col := 0}] 1 (some 2) 0, .exchange (.hash [0]) 0, .scan "nums"])
  , ("sort.order-preserving-variants",
      [.sort [{col := 0}] 0 none 0, .exchange .single 0, .scan "nums"])
  , ("agg.eager",
      [.aggregate (distinctGroup 1) 0, .join .semi (.eq (.col 0) (.col 1)) 0 1,
       .project [.col 0] 0, .scan "nums"])
  , ("agg.pullup",
      [.join .semi (.eq (.col 0) (.col 1)) 0 2, .aggregate (distinctGroup 1) 0,
       .project [.col 0] 0, .scan "nums"])
  , ("setop.intersect-except-join",
      [.minus false 0 1, .project [.col 0, .col 1] 1, .project [.col 0, .col 1] 1,
       .scan "left", .scan "right"])
  , ("agg.groupby-reduce",
      [.aggregate {keys := [.col 1, .col 0, .col 1], calls := [{fn := .count}]} 0, .scan "left"])
  , ("agg.groupby-reorder",
      [.aggregate {keys := [.col 1, .col 0], calls := [{fn := .count}]} 0,
       .sort [{col := 0}] 0 none 0, .scan "left"])
  , ("win.topn",
      [.filter (.eq (.col 1) (.lit (.num 1))) 0,
       .window {order := [{col := 0}], functions := [.rowNumber]} 0,
       .project [.col 0] 0, .scan "nums"])
  , ("agg.merge-stacked",
      [.aggregate (globalGroup [.sum (.col 0)]) 0,
       .aggregate (globalGroup [.sum (.col 0)]) 0, .scan "nums"])
  , ("win.to-agg",
      [.window {functions := [.aggregate {fn := .avg (.col 0)} (.rows none none),
        .aggregate {fn := .count} (.range none none)]} 0, .scan "nums"])
  , ("win.prune",
      [.project [.col 0] 0, .window {order := [{col := 0}], functions := [.rowNumber]} 0,
       .project [.col 0] 0, .scan "nums"])
  , ("agg.filter-extract",
      [.aggregate {keys := [], calls :=
        [{fn := .count, filter := .gt (.col 0) (.lit 15)},
         {fn := .sum (.col 0), filter := .gt (.col 0) (.lit 15)}]} 0, .scan "left"])
  , ("agg.distinct-split", [.aggregate {calls := [{fn := .countExpr (.col 0), distinct := true},
        {fn := .count}]} 0, .scan "nums"])
  , ("agg.injective-key-elim", [.aggregate {keys := [.col 0, .abs (.col 0)], calls := []} 0, .scan "nums"])
  , ("agg.domain-restriction", [.aggregate (globalGroup [.count]) 0, .join .semi (.const true) 1 0,
       .project [.col 0] 0, .scan "nums"])
  , ("agg.distinct-join-components", [.aggregate (distinctGroup 1) 0, .join .semi (.const true) 0 0,
       .project [.col 0] 0, .scan "nums"])
  , ("agg.semi-cte-reuse", [.join .semi (.const true) 1 2, .tableSpool 0,
       .aggregate (distinctGroup 1) 0, .scan "nums"])
  , ("agg.limited-distinct", [.sort [] 0 (some 1) 0, .union false 0 0, .scan "nums"])
  , ("agg.groupby-top-key", [.sort [{col := 0}] 0 (some 2) 0,
       .aggregate {keys := [.col 0], calls := [{fn := .count}]} 0, .scan "nums"])
  , ("agg.measures", [.aggregate (globalGroup [.avg (.col 0)]) 0, .project [.col 0] 0, .scan "nums"])
  , ("agg.percentile-fusion", [.join .inner (.const true) 0 1,
       .sort [{col := 0}] 0 (some 1) 1, .sort [{col := 0}] 1 (some 1) 0, .scan "nums"])
  , ("col.topn-metric-first", [.sort [{col := 1}] 0 (some 2) 0,
       .aggregate {keys := [.col 0], calls := [{fn := .count},{fn := .sum (.col 0)}]} 0, .scan "nums"])
  , ("col.tsdb-post-agg-dim-extract", [.aggregate
       {keys := [.col 0, .call (.coalesce .number) (.col 0) (.lit 0)], calls := []} 0, .scan "nums"])
  , ("setop.union-streaming", [.calc (.gt (.col 0) (.lit 0)) [.col 0] 0, .union true 0 0, .scan "nums"])
  , ("sort.local-sort-widen", [.sort [{col := 0}] 1 (some 2) 0, .exchange .single 0, .scan "nums"])
  , ("sort.interesting-orders-fsm", [.sort [{col := 0}] 0 none 0, .tableSpool 0,
       .sort [] 0 (some 1) 0, .scan "nums"])
  , ("sort.split-span-union", [.sort [{col := 0},{col := 1}] 0 none 0, .union true 0 1,
       .project [.lit 1,.col 0] 1, .project [.lit 2,.col 0] 0, .scan "nums"])
  , ("sort.limit-proj-push",
      [.sort [] 1 (some 2) 0, .project [.col 0] 0, .sort [{col := 0}] 0 none 0, .scan "left"])
  , ("sort.topn-left-join-push",
      [.sort [{col := 0}] 0 (some 2) 0, .join (.left 2) (.eq (.col 0) (.col 2)) 0 2,
       .project [.col 0, .col 1] 0, .scan "left",
       .aggregate {keys := [.col 0], calls := [{fn := .count}]} 0, .scan "right"])
  , ("sort.topk-semi-eligibility",
      [.sort [{col := 0}] 0 (some 2) 0, .join .inner (.eq (.col 0) (.col 2)) 0 1,
       .scan "left", .scan "right"])
  , ("win.join-pushdown", [.join .semi (.const true) 0 1,
       .window {functions := [.rowNumber]} 0, .scan "nums"]) ]

private def exercisesCandidate (r : DAG.Rule) : Bool := Id.run do
  let some (_, g) := candidateWitnesses.find? (·.1 == r.id) | return false
  let some p := CertifiedPlan.check analyticalSources (.single g) | return false
  return (r.offer p.val).any fun a =>
    a.output.dag != p.val.dag &&
    a.output.dag.eval analyticalDB == p.val.dag.eval analyticalDB &&
    a.output.dag.eval emptyDB == p.val.dag.eval emptyDB

#guard candidateWitnesses.length == analyticalRegistry.rules.length
#guard analyticalRegistry.rules.all exercisesCandidate

-- 6c. Empty global aggregate over UNION ALL & NULL-only groups
private def globalAggUnion : Graph :=
  [ .aggregate
      { keys := []
        calls := [ { fn := .count }, { fn := .countExpr (.col 0) }
                 , { fn := .sum (.col 0) }, { fn := .min (.col 0) }, { fn := .max (.col 0) } ] } 0
  , .union true 0 1, .scan "left", .scan "right" ]

#guard Id.run do
  let some p := CertifiedPlan.check analyticalSources (.single globalAggUnion) | return false
  let some r := analyticalCandidateRules.find? (·.id == "aggregate.union-pushdown") | return false
  let alts := r.offer p.val
  return !alts.isEmpty && alts.all fun a =>
    a.output.dag.eval analyticalDB == p.val.dag.eval analyticalDB &&
    a.output.dag.eval emptyDB == [[[0, 0, .null, .null, .null]]]

-- 6d. Multi-root & shared-diamond preservation: two consumers requiring different orders
private def multiRootOrders : MultiRoot :=
  ⟨ [ .aggregate { keys := [], calls := [{ fn := .count }] } 0
    , .sort [{ col := 0 }] 0 none 1
    , .sort [{ col := 0, descending := true }] 0 none 0
    , .scan "nums" ]
  , [0, 1, 2, 0] ⟩

#guard Id.run do
  let some p := CertifiedPlan.check analyticalSources multiRootOrders | return false
  let some r := aggregateRules.find? (·.id == "aggregate.reduce") | return false
  let alts := r.offer p.val
  return alts.any fun a =>
    a.output.dag != multiRootOrders &&
    a.output.dag.eval analyticalDB == multiRootOrders.eval analyticalDB

-- Shared diamond under aggregate.union-pushdown + repeated roots [0, 1, 0]
private def sharedUnionMultiRoot : MultiRoot :=
  ⟨aggUnionPushdownWitness, [0, 1, 0]⟩

#guard Id.run do
  let some p := CertifiedPlan.check analyticalSources sharedUnionMultiRoot | return false
  let some r := analyticalCandidateRules.find? (·.id == "aggregate.union-pushdown") | return false
  let alts := r.offer p.val
  return alts.any fun a =>
    a.output.dag != sharedUnionMultiRoot &&
    a.output.dag.eval analyticalDB == sharedUnionMultiRoot.eval analyticalDB

-- 6e. Full Optimizer pipeline (exact + HEP) with analytical candidate registry
private def analyticalOpt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 }
  , registry := analyticalRegistry }

#guard Id.run do
  let req : OptimizationRequest := { plan := .single aggReuseWitness, sources := analyticalSources }
  let some r := analyticalOpt.optimize req | return false
  return r.execute analyticalDB == ([aggReuseWitness].map (eval analyticalDB))

#guard Id.run do
  let req : OptimizationRequest :=
    { plan := sharedUnionMultiRoot, sources := analyticalSources, strategy := .hep 3 }
  let some r := analyticalOpt.optimize req | return false
  return r.execute analyticalDB == sharedUnionMultiRoot.eval analyticalDB

-- 6f. Adversarial negative controls & proved counterexamples

-- Negative control 1: AVG and COUNT(DISTINCT) MUST NOT be pushed through UNION ALL
private def avgUnionGuard : Graph :=
  [.aggregate { keys := [.col 1], calls := [{ fn := .avg (.col 0) }] } 0,
   .union true 0 1, .scan "left", .scan "right"]
private def distinctCountUnionGuard : Graph :=
  [.aggregate { keys := [.col 1], calls := [{ fn := .countExpr (.col 0), distinct := true }] } 0,
   .union true 0 1, .scan "left", .scan "right"]

#guard Id.run do
  let some p1 := CertifiedPlan.check analyticalSources (.single avgUnionGuard) | return false
  let some p2 := CertifiedPlan.check analyticalSources (.single distinctCountUnionGuard) | return false
  let some r := analyticalCandidateRules.find? (·.id == "aggregate.union-pushdown") | return false
  return (r.offer p1.val).isEmpty && (r.offer p2.val).isEmpty

-- Negative control 2: GROUP BY 'const' (no non-constant key) MUST NOT drop to global GROUP BY ()
private def constOnlyGroup : Graph :=
  [.aggregate { keys := [.lit (.text "only")], calls := [{ fn := .count }] } 0, .scan "left"]
private def unsoundGlobalDrop : Graph :=
  [.project [.lit (.text "only"), .col 0] 0,
   .aggregate { keys := [], calls := [{ fn := .count }] } 0, .scan "left"]

#guard Id.run do
  let some p := CertifiedPlan.check analyticalSources (.single constOnlyGroup) | return false
  let some r := analyticalCandidateRules.find? (·.id == "aggregate.const-keys") | return false
  return (r.offer p.val).isEmpty

theorem const_only_groupby_empty_unsound :
    eval emptyDB constOnlyGroup ≠ eval emptyDB unsoundGlobalDrop := by
  decide

-- Negative control 3: MINUS of same-source filters MUST NOT rewrite to `.and p (.neg q)` (3VL!)
private def minusFiltersUnknown : Graph :=
  [ .minus true 0 1
  , .filter (.const true) 1
  , .filter .unknown 0
  , .scan "nums" ]
private def unsoundMinusNeg : Graph :=
  [ .filter (.and (.const true) (.neg .unknown)) 0, .scan "nums" ]

theorem minus_same_source_neg_unsound :
    eval analyticalDB minusFiltersUnknown ≠ eval analyticalDB unsoundMinusNeg := by
  decide

-- Negative control 4: Duplicate-sensitive setop (UNION ALL vs UNION DISTINCT)
private def unionAllDup : Graph := [.union true 0 1, .scan "nums", .scan "nums"]
private def unionDistinctDup : Graph := [.union false 0 1, .scan "nums", .scan "nums"]
#guard eval analyticalDB unionAllDup != eval analyticalDB unionDistinctDup

-- Negative control 5: Order ties — dropping inner sort under a different outer sort is unsound!
private def tiedRows : DB := fun _ => [[1, .null], [1, 1]]
private def sortBy0Then1 : Graph :=
  [.sort [{ col := 0 }] 0 none 0, .sort [{ col := 1 }] 0 none 0, .scan "left"]
private def sortBy0Only : Graph :=
  [.sort [{ col := 0 }] 0 none 0, .scan "left"]

theorem drop_inner_sort_ties_unsound :
    eval tiedRows sortBy0Then1 ≠ eval tiedRows sortBy0Only := by
  have hne : (Cell.null : Cell) ≠ (1 : Cell) := by decide
  simp [eval, tables, tabulate, DAG.read, Node.exec, tiedRows, sortBy0Then1, sortBy0Only,
    orderRows, limitRows, List.mergeSort, List.merge, compareRows, SortKey.compareRows,
    Row.atCol, hne]

-- 6g. Measurements: rows entering final grouping & limit across partition sizes
private def makePartitionDB (nPerBranch groups : Nat) : DB := fun
  | "left" => (List.range nPerBranch).map fun (i : Nat) => [.num (i : ℚ), .text s!"g{i % groups}"]
  | "right" => (List.range nPerBranch).map fun (i : Nat) => [.num (i : ℚ), .text s!"g{i % groups}"]
  | _ => []

private def measureUnionPushdown (nPerBranch groups : Nat) : Nat × Nat :=
  let d := makePartitionDB nPerBranch groups
  let origInput := (read (tables d aggUnionPushdownWitness) 1).length
  let rewritten := (aggUnionPushdownRule.toPass "p").apply aggUnionPushdownWitness
  let finalInput := (read (tables d rewritten) 1).length
  (origInput, finalInput)

-- With 50 rows/branch (100 total) and 4 groups: final aggregate receives 8 rows instead of 100
#guard measureUnionPushdown 50 4 == (100, 8)
-- With 50 rows/branch (100 total) and 5 groups: final aggregate receives 10 rows instead of 100
#guard measureUnionPushdown 50 5 == (100, 10)

private def measureLimitPushdown (nPerBranch : Nat) : Nat × Nat :=
  let d := makePartitionDB nPerBranch 4
  let origUnion := (read (tables d sortLimitPushdownWitness) 1).length
  let rewritten := (sortLimitPushdownRule.toPass "p").apply sortLimitPushdownWitness
  let pushedUnion := (read (tables d rewritten) 1).length
  (origUnion, pushedUnion)

-- OFFSET 2 LIMIT 2 over 50+50 UNION ALL: union materializes 8 rows (4+4) instead of 100
#guard measureLimitPushdown 50 == (100, 8)

end SummonDB.Tests.Rules.Analytical.Acceptance
