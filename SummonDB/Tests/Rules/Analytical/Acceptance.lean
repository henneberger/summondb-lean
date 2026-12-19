import SummonDB.Optimizer.Checked
import SummonDB.Rules.Sort.Limit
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
private def opt : Optimizer := { stats := stats, passes := [composeLimits] }
private def optWithShare : Optimizer := { stats := stats, passes := [composeLimits, share] }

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
#guard opt.checkedGraph sources boundedOuterTighter ==
  some [.sort [] 3 (some 2) 1, .values [] [], .scan "items"]
#guard opt.checkedGraph sources boundedOuterTighter (some 1) ==
  some [.sort [] 3 (some 2) 1, .values [] [], .scan "items"]
#guard opt.checkedGraph sources sharedByTwoOuters ==
  some [ .union true 0 1
       , .sort [] 3 (some 3) 2
       , .sort [] 2 (some 2) 1
       , .values [] []
       , .scan "items" ]
#guard optWithShare.checkedGraph sources sharedZeroBranch ==
  opt.checkedGraph sources sharedZeroBranch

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

example (srcs : Schemas) (g out : MultiRoot) (w : Option Nat)
    (h : opt.checked srcs g w = some out) :
    MultiRoot.Equivalent out g ∧ ∃ s, MultiRoot.validate srcs g = some s ∧ MultiRoot.validate srcs out = some s :=
  opt.checked_sound srcs g out w h

/-- Counterexample: composing an ordered outer limit with an unordered inner limit is unsound. -/
theorem ordered_over_unordered_unsound :
    ∃ (d : DB), eval d orderedOverUnordered ≠ eval d unsoundOrderedCompose := by
  have hne : (Cell.null : Cell) ≠ (1 : Cell) := by decide
  refine ⟨fun _ => [[.null], [.null], [1]], ?_⟩
  simp [eval, tables, tabulate, DAG.read, Node.exec, orderedOverUnordered, unsoundOrderedCompose,
    asc0, orderRows, limitRows, List.mergeSort, List.merge, compareRows, SortKey.compareRows,
    Row.atCol, hne]

end SummonDB.Tests.Rules.Analytical.Acceptance
