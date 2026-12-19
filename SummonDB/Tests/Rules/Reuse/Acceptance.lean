import SummonDB.Rules.Recursion.ZeroLimit
import SummonDB.Rules.Materialization.Share
import SummonDB.Cost.Model

namespace SummonDB.Tests.Rules.Reuse.Acceptance
open DAG

private def numSchema : Schema := [.number]
private def edgeSchema : Schema := [.number, .number]

private def sources : Schemas := fun
  | "seed" => some numSchema
  | "edges" => some edgeSchema
  | _ => none

private def sampleDB : DB := fun
  | "seed" => [[1], [2], [2], [.null], [.null]]
  | "edges" => [[1, 2], [2, 3], [3, 1]]
  | _ => []

private def eqJoin : Pred := .eq (.col 0) (.col 1)

private def zeroAllSpec : Iteration :=
  { condition := eqJoin, project := [.col 2], all := true, limit := 0 }

private def zeroDistinctSpec : Iteration :=
  { condition := eqJoin, project := [.col 2], all := false, limit := 0 }

private def positiveSpec (n : Nat) : Iteration :=
  { condition := eqJoin, project := [.col 2], all := false, limit := n }

private def seedValues : Node := .values numSchema [[1], [2], [2], [.null], [.null]]
private def emptySeed : Node := .values numSchema []
private def cycleEdges : Node := .values edgeSchema [[1, 2], [2, 3], [3, 1]]

-- 1. Zero-limit ALL: bypasses directly to seed, preserves duplicates & NULLs, prunes unused links.
private def zeroAllScan : Graph :=
  [.repeatUnion zeroAllSpec 0 1, .scan "seed", .scan "edges"]

#guard step zeroLimit zeroAllScan == [.scan "seed", .values [] []]
#guard eval sampleDB (step zeroLimit zeroAllScan) == [[1], [2], [2], [.null], [.null]]
#guard eval sampleDB (step zeroLimit zeroAllScan) == eval sampleDB zeroAllScan
#guard validate sources zeroAllScan == some numSchema
#guard validate sources (step zeroLimit zeroAllScan) == some numSchema

theorem zeroAllScan_sound (db : DB) :
    eval db (step zeroLimit zeroAllScan) = eval db zeroAllScan :=
  step_zeroLimit_equivalent zeroAllScan db

theorem zeroAllScan_validates :
    validate sources (step zeroLimit zeroAllScan) = some numSchema :=
  step_zeroLimit_validate sources zeroAllScan numSchema rfl

-- Modeled cost decreases when unused edges scan is pruned (separate from semantic proof).
private def sampleStats : Stats :=
  { rows := fun | "seed" => 10 | "edges" => 100 | _ => 0, selectivity := fun _ => 5000 }

#guard DAG.cost sampleStats {} (step zeroLimit zeroAllScan) < DAG.cost sampleStats {} zeroAllScan

-- 2. Zero-limit DISTINCT: reduces to .intersect false i i, deduplicates seed & NULLs, prunes links.
private def zeroDistinctScan : Graph :=
  [.repeatUnion zeroDistinctSpec 0 1, .scan "seed", .scan "edges"]

#guard step zeroLimit zeroDistinctScan == [.intersect false 0 0, .scan "seed", .values [] []]
#guard eval sampleDB (step zeroLimit zeroDistinctScan) == [[1], [2], [.null]]
#guard eval sampleDB (step zeroLimit zeroDistinctScan) == eval sampleDB zeroDistinctScan
#guard validate sources zeroDistinctScan == some numSchema
#guard validate sources (step zeroLimit zeroDistinctScan) == some numSchema

theorem zeroDistinctScan_sound (db : DB) :
    eval db (step zeroLimit zeroDistinctScan) = eval db zeroDistinctScan :=
  step_zeroLimit_equivalent zeroDistinctScan db

theorem zeroDistinctScan_validates :
    validate sources (step zeroLimit zeroDistinctScan) = some numSchema :=
  step_zeroLimit_validate sources zeroDistinctScan numSchema rfl

-- 3. Empty seed for both ALL and DISTINCT.
private def zeroAllEmpty : Graph :=
  [.repeatUnion zeroAllSpec 0 1, emptySeed, cycleEdges]

private def zeroDistinctEmpty : Graph :=
  [.repeatUnion zeroDistinctSpec 0 1, emptySeed, cycleEdges]

#guard eval sampleDB (step zeroLimit zeroAllEmpty) == []
#guard eval sampleDB (step zeroLimit zeroDistinctEmpty) == []
#guard validate sources (step zeroLimit zeroAllEmpty) == some numSchema
#guard validate sources (step zeroLimit zeroDistinctEmpty) == some numSchema

-- 4. Shared seed with a sibling bag consumer (ALL case): both consumers share one seed node.
private def sharedSeedAll : Graph :=
  [.union true 0 1, .repeatUnion zeroAllSpec 0 1, .scan "seed", .scan "edges"]

#guard step zeroLimit sharedSeedAll == [.union true 0 0, .scan "seed", .values [] []]
#guard eval sampleDB (step zeroLimit sharedSeedAll) == eval sampleDB sharedSeedAll
#guard validate sources sharedSeedAll == some numSchema
#guard validate sources (step zeroLimit sharedSeedAll) == some numSchema

theorem sharedSeedAll_sound (db : DB) :
    eval db (step zeroLimit sharedSeedAll) = eval db sharedSeedAll :=
  step_zeroLimit_equivalent sharedSeedAll db

-- 5. Shared seed with a sibling bag consumer (DISTINCT case):
--    repeatUnion consumer sees deduplicated seed, while sibling consumer still sees raw duplicates.
private def sharedSeedDistinct : Graph :=
  [.union true 0 1, .repeatUnion zeroDistinctSpec 0 1, .scan "seed", .scan "edges"]

#guard step zeroLimit sharedSeedDistinct ==
  [.union true 0 1, .intersect false 0 0, .scan "seed", .values [] []]
#guard eval sampleDB (step zeroLimit sharedSeedDistinct) ==
  [[1], [2], [.null], [1], [2], [2], [.null], [.null]]
#guard eval sampleDB (step zeroLimit sharedSeedDistinct) == eval sampleDB sharedSeedDistinct
#guard validate sources sharedSeedDistinct == some numSchema
#guard validate sources (step zeroLimit sharedSeedDistinct) == some numSchema

theorem sharedSeedDistinct_sound (db : DB) :
    eval db (step zeroLimit sharedSeedDistinct) = eval db sharedSeedDistinct :=
  step_zeroLimit_equivalent sharedSeedDistinct db

-- 6. Shared links producer: links stays live because another consumer still references it.
private def sharedLinks : Graph :=
  [.union true 0 2,
   .repeatUnion zeroAllSpec 0 2,
   .scan "seed",
   .project [.col 0] 0,
   .scan "edges"]

#guard step zeroLimit sharedLinks ==
  [.union true 0 1, .scan "seed", .project [.col 0] 0, .scan "edges"]
#guard eval sampleDB (step zeroLimit sharedLinks) == eval sampleDB sharedLinks
#guard validate sources sharedLinks == some numSchema
#guard validate sources (step zeroLimit sharedLinks) == some numSchema

theorem sharedLinks_sound (db : DB) :
    eval db (step zeroLimit sharedLinks) = eval db sharedLinks :=
  step_zeroLimit_equivalent sharedLinks db

-- 7. Stacked zero-limit repeatUnions reduce cleanly in one pass.
private def stackedZero : Graph :=
  [.repeatUnion zeroDistinctSpec 0 2,
   .repeatUnion zeroAllSpec 0 1,
   seedValues,
   cycleEdges]

#guard step zeroLimit stackedZero ==
  [.intersect false 0 0, seedValues, .values [] []]
#guard eval sampleDB (step zeroLimit stackedZero) == [[1], [2], [.null]]
#guard eval sampleDB (step zeroLimit stackedZero) == eval sampleDB stackedZero
#guard validate sources (step zeroLimit stackedZero) == some numSchema

-- 8. Targeted per-node application via zeroLimitAt rewrites only the selected producer.
private def twoZeroUnions : Graph :=
  [.union true 0 1,
   .repeatUnion zeroAllSpec 1 2,
   .repeatUnion zeroDistinctSpec 0 1,
   .scan "seed",
   .scan "edges"]

-- Producer index 2 from oldest is `.repeatUnion zeroDistinctSpec 0 1`; index 3 is `zeroAllSpec`.
#guard step (zeroLimitAt 2) twoZeroUnions ==
  [.union true 0 1,
   .repeatUnion zeroAllSpec 1 2,
   .intersect false 0 0,
   .scan "seed",
   .scan "edges"]
#guard eval sampleDB (step (zeroLimitAt 2) twoZeroUnions) == eval sampleDB twoZeroUnions
#guard validate sources (step (zeroLimitAt 2) twoZeroUnions) == some numSchema

-- 9. Composition with Materialization.Share preserves semantics and deduplicates shared scans.
private def duplicatedSeedZero : Graph :=
  [.union true 0 2,
   .repeatUnion zeroDistinctSpec 0 2,
   .scan "seed",
   .scan "seed",
   .scan "edges"]

#guard eval sampleDB (step share (step zeroLimit duplicatedSeedZero)) ==
  eval sampleDB duplicatedSeedZero
#guard validate sources (step share (step zeroLimit duplicatedSeedZero)) == some numSchema

-- 10. Negative case: positive iteration limit (including cyclic edges) MUST NOT be reduced.
private def cyclicClosure : Graph :=
  [.repeatUnion (positiveSpec 8) 0 1, .values numSchema [[1]], cycleEdges]

private def oneStepClosure : Graph :=
  [.repeatUnion (positiveSpec 1) 0 1, .values numSchema [[1]], cycleEdges]

#guard step zeroLimit cyclicClosure == cyclicClosure
#guard eval sampleDB (step zeroLimit cyclicClosure) == [[1], [2], [3]]
#guard step zeroLimit oneStepClosure == oneStepClosure
#guard eval sampleDB (step zeroLimit oneStepClosure) == [[1], [2]]

-- 11. Adversarial counterexample: bypassing seed directly when all = false is UNSOUND.
private def distinctDupSeed : Graph :=
  [.repeatUnion zeroDistinctSpec 0 1, .values numSchema [[1], [1]], cycleEdges]

private def unsoundBypass : Graph :=
  [.values numSchema [[1], [1]]]

#guard eval sampleDB distinctDupSeed == [[1]]
#guard eval sampleDB unsoundBypass == [[1], [1]]
#guard eval sampleDB distinctDupSeed != eval sampleDB unsoundBypass

theorem distinct_bypass_counterexample :
    eval sampleDB distinctDupSeed ≠ eval sampleDB unsoundBypass := by
  decide

-- 12. Regression: non-recursive graph is unchanged.
private def plainGraph : Graph :=
  [.filter (.gt (.col 0) (.lit 1)) 0, .scan "seed"]

#guard step zeroLimit plainGraph == plainGraph

end SummonDB.Tests.Rules.Reuse.Acceptance
