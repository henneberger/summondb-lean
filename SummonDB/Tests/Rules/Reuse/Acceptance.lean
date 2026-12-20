import SummonDB.Rules.Recursion.ZeroLimit
import SummonDB.Rules.Recursion.Simplify
import SummonDB.Rules.Decorrelation.Eliminate
import SummonDB.Rules.Materialization.Share
import SummonDB.Rules.Materialization.EquivShare
import SummonDB.Rules.Materialization.SnapshotSetOp
import SummonDB.Cost.Model

namespace SummonDB.Tests.Rules.Reuse.Acceptance
open DAG
open SummonDB.Rules.Decorrelation
open SummonDB.Rules.Recursion
open SummonDB.Rules.Materialization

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

/-! ## Wave 11 Acceptance Suite: Decorrelation, Recursion, Sharing, Spool, Snapshot & SetOps -/

private def pairSchema : Schema := [.number, .number]

private def extSources : Schemas := fun
  | "seed" => some numSchema
  | "edges" => some edgeSchema
  | "outer" => some numSchema
  | "inner" => some numSchema
  | "tenant_seed" => some pairSchema
  | "tenant_edges" => some [.number, .number, .number]
  | "versions" => some pairSchema
  | _ => none

private def extDB : DB := fun
  | "seed" => [[1], [2], [2], [.null], [.null]]
  | "edges" => [[1, 2], [2, 3], [3, 1]]
  | "outer" => [[1], [2], [1], [3], [.null]]
  | "inner" => [[1], [2], [2]]
  | "tenant_seed" => [[42, 1], [99, 1], [42, 1]]
  | "tenant_edges" => [[42, 1, 2], [42, 2, 3], [99, 1, 5]]
  | "versions" => [[1, 5], [2, 10], [6, .null]]
  | _ => []

-- 13. Decorrelation with repeated outer bindings (SEMI / ANTI with fetch = some 1):
--     Repeated outer row [1] MUST stay duplicated; fetch = some 1 drops to standard join.
private def corrSemiDupOuter : Graph :=
  [.correlate .semi (.eq (.col 0) (.col 1)) (some 1) 0 1, .scan "outer", .scan "inner"]

#guard step correlateDecorrelate corrSemiDupOuter ==
  [.join .semi (.eq (.col 0) (.col 1)) 0 1, .scan "outer", .scan "inner"]
#guard eval extDB (step correlateDecorrelate corrSemiDupOuter) == [[1], [2], [1]]
#guard eval extDB (step correlateDecorrelate corrSemiDupOuter) == eval extDB corrSemiDupOuter
#guard validate extSources corrSemiDupOuter == some numSchema
#guard validate extSources (step correlateDecorrelate corrSemiDupOuter) == some numSchema

theorem corrSemiDupOuter_sound (db : DB) :
    eval db (step correlateDecorrelate corrSemiDupOuter) = eval db corrSemiDupOuter :=
  step_correlateDecorrelate_equivalent corrSemiDupOuter db

theorem corrSemiDupOuter_validates :
    validate extSources (step correlateDecorrelate corrSemiDupOuter) = some numSchema :=
  step_correlateDecorrelate_validate extSources corrSemiDupOuter numSchema rfl

-- 14. Decorrelation with empty inner results (SEMI, ANTI, LEFT, INNER):
--     ANTI bypasses outer directly; SEMI becomes empty; LEFT preserves outer rows with NULLs.
private def corrAntiEmptyInner : Graph :=
  [.correlate .anti (.eq (.col 0) (.col 1)) (some 1) 0 1, .scan "outer", .values numSchema []]

private def corrSemiEmptyInner : Graph :=
  [.correlate .semi (.eq (.col 0) (.col 1)) (some 1) 0 1, .scan "outer", .values numSchema []]

private def corrLeftEmptyInner : Graph :=
  [.correlate (.left 1) (.eq (.col 0) (.col 1)) (some 1) 0 1, .scan "outer", .values numSchema []]

#guard step correlateDecorrelate corrAntiEmptyInner == [.scan "outer", .values [] []]
#guard eval extDB (step correlateDecorrelate corrAntiEmptyInner) == eval extDB corrAntiEmptyInner
#guard eval extDB (step correlateDecorrelate corrSemiEmptyInner) == []
#guard eval extDB (step correlateDecorrelate corrSemiEmptyInner) == eval extDB corrSemiEmptyInner
#guard step correlateDecorrelate corrLeftEmptyInner ==
  [.join (.left 1) (.eq (.col 0) (.col 1)) 0 1, .scan "outer", .values numSchema []]
#guard eval extDB (step correlateDecorrelate corrLeftEmptyInner) ==
  [[1, .null], [2, .null], [1, .null], [3, .null], [.null, .null]]
#guard validate extSources (step correlateDecorrelate corrLeftEmptyInner) == some pairSchema

-- Scalar decorrelation: inner has CardBound.upper = some 1 (global aggregate), fetch = some 1 drops.
private def corrScalarLeft : Graph :=
  [.correlate (.left 1) (.const true) (some 1) 0 1,
   .scan "outer",
   .aggregate (globalGroup [.count]) 0,
   .scan "inner"]

#guard (step correlateDecorrelate corrScalarLeft).head? ==
  some (.join (.left 1) (.const true) 0 1)
#guard eval extDB (step correlateDecorrelate corrScalarLeft) == eval extDB corrScalarLeft
#guard validate extSources (step correlateDecorrelate corrScalarLeft) == some pairSchema

-- Negative control: correlate .inner with fetch = some 1 over unbounded right scan MUST NOT unnest.
private def corrInnerUnbounded : Graph :=
  [.correlate .inner (.const true) (some 1) 0 1, .scan "outer", .scan "inner"]

#guard step correlateDecorrelate corrInnerUnbounded == corrInnerUnbounded

-- 15. Empty-seed recursion elimination (`rec.empty-seed`):
private def emptySeedRec : Graph :=
  [.repeatUnion (positiveSpec 5) 0 1, .values numSchema [], .scan "edges"]

#guard step Rules.Recursion.emptySeed emptySeedRec == [.values numSchema [], .values [] []]
#guard eval extDB (step Rules.Recursion.emptySeed emptySeedRec) == []
#guard validate extSources (step Rules.Recursion.emptySeed emptySeedRec) == some numSchema

theorem emptySeedRec_sound (db : DB) :
    eval db (step Rules.Recursion.emptySeed emptySeedRec) = eval db emptySeedRec :=
  step_sound Rules.Recursion.emptySeed emptySeedRec db

-- 16. 1-step bounded unrolling (`rec.unroll`) with duplicate paths & cyclic edges:
private def oneStepAllDup : Graph :=
  [.repeatUnion { condition := eqJoin, project := [.col 2], all := true, limit := 1 } 0 1,
   .values numSchema [[1], [1]],
   cycleEdges]

private def oneStepDistinctDup : Graph :=
  [.repeatUnion { condition := eqJoin, project := [.col 2], all := false, limit := 1 } 0 1,
   .values numSchema [[1], [1]],
   cycleEdges]

#guard eval extDB (step unrollOne oneStepAllDup) == [[1], [1], [2], [2]]
#guard eval extDB (step unrollOne oneStepAllDup) == eval extDB oneStepAllDup
#guard eval extDB (step unrollOne oneStepDistinctDup) == [[1], [2]]
#guard eval extDB (step unrollOne oneStepDistinctDup) == eval extDB oneStepDistinctDup
#guard validate extSources (step unrollOne oneStepAllDup) == some numSchema
#guard validate extSources (step unrollOne oneStepDistinctDup) == some numSchema

-- Negative control: limit = 2 MUST NOT be unrolled by unrollOne.
#guard step unrollOne cyclicClosure == cyclicClosure

-- 17. Recursive predicate pushdown (`rec.pred-pushdown`) across fixed-point boundary:
--     Tenant column (col 0) is preserved identically by project [.col 0, .col 4].
private def tenantSpec : Iteration :=
  { condition := .and (.eq (.col 0) (.col 2)) (.eq (.col 1) (.col 3)),
    project := [.col 0, .col 4],
    all := false,
    limit := 4 }

private def tenantRecFiltered : Graph :=
  [.filter (.eq (.col 0) (.lit 42)) 0,
   .repeatUnion tenantSpec 0 1,
   .values pairSchema [[42, 1], [99, 1], [42, 1]],
   .scan "tenant_edges"]

#guard eval extDB (step predPushdown tenantRecFiltered) == [[42, 1], [42, 2], [42, 3]]
#guard eval extDB (step predPushdown tenantRecFiltered) == eval extDB tenantRecFiltered
#guard validate extSources tenantRecFiltered == some pairSchema
#guard validate extSources (step predPushdown tenantRecFiltered) == some pairSchema

theorem tenantRecFiltered_sound (db : DB) :
    eval db (step predPushdown tenantRecFiltered) = eval db tenantRecFiltered :=
  step_sound predPushdown tenantRecFiltered db

-- Negative control: filtering on target node column (col 1, NOT invariant) MUST NOT push down!
private def tenantRecNonInvariant : Graph :=
  [.filter (.eq (.col 1) (.lit 3)) 0,
   .repeatUnion tenantSpec 0 1,
   .values pairSchema [[42, 1], [99, 1]],
   .scan "tenant_edges"]

#guard step predPushdown tenantRecNonInvariant == tenantRecNonInvariant
#guard eval extDB tenantRecNonInvariant == [[42, 3]]

-- 18. Generalized sharing across remapped references and transparent spools (`materialize.equiv-share`):
--     Two identical filters where one reads `.scan "outer"` directly and the other reads through `.tableSpool`.
private def spooledDupGraph : Graph :=
  [.union true 0 1,
   .filter (.gt (.col 0) (.lit 1)) 1,
   .filter (.gt (.col 0) (.lit 1)) 1,
   .tableSpool 0,
   .scan "outer"]

-- Plain syntactic `share` cannot merge the two filters because one references the spool (offset 1)
-- and the other references the scan (offset 2). `equivShare` resolves transparent wrappers and shares them!
#guard (step equivShare spooledDupGraph).length < spooledDupGraph.length
#guard (step share spooledDupGraph).length == spooledDupGraph.length
#guard eval extDB (step equivShare spooledDupGraph) == eval extDB spooledDupGraph
#guard validate extSources (step equivShare spooledDupGraph) == some numSchema
-- Nested redundant spool collapses:
private def nestedSpool : Graph := [.tableSpool 0, .tableSpool 0, .scan "outer"]
#guard step equivShare nestedSpool == [.tableSpool 0, .scan "outer"]
#guard step spoolInline nestedSpool == [.scan "outer"]

-- 19. Snapshot validity & stale-view safety (`materialize.snapshot`):
--     Idempotent nested snapshot collapses; degenerate [t, t) becomes empty;
--     two roots with different asOf timestamps MUST remain distinct (no stale view!).
private def nestedSnapshot : Graph :=
  [.snapshot 0 1 3 0, .snapshot 0 1 3 0, .scan "versions"]

private def emptyIntervalSnapshot : Graph :=
  [.snapshot 0 0 3 0, .scan "versions"]

#guard step snapshotSimplify nestedSnapshot == [.snapshot 0 1 3 0, .scan "versions"]
#guard eval extDB (step snapshotSimplify nestedSnapshot) == [[1, 5], [2, 10]]
#guard eval extDB (step snapshotSimplify emptyIntervalSnapshot) == []
#guard validate extSources (step snapshotSimplify nestedSnapshot) == some pairSchema

private def staleViewMultiRoot : MultiRoot :=
  ⟨[.snapshot 0 1 3 1, .snapshot 0 1 7 0, .scan "versions"], [0, 1]⟩

#guard (staleViewMultiRoot.rebuild snapshotSimplifyRule none).eval extDB ==
  [[[1, 5], [2, 10]], [[2, 10], [6, .null]]]
#guard (staleViewMultiRoot.rebuild equivShareRule none).eval extDB ==
  staleViewMultiRoot.eval extDB
#guard (staleViewMultiRoot.eval extDB)[0]? != (staleViewMultiRoot.eval extDB)[1]?

theorem staleViewMultiRoot_equiv (db : DB) :
    (staleViewMultiRoot.rebuild equivShareRule none).eval db = staleViewMultiRoot.eval db :=
  MultiRoot.rebuild_correct equivShareRule none db staleViewMultiRoot

-- 20. Set-operation reuse and flattening (`merge.setop-reuse` / `merge.setop-flatten`):
private def selfIntersectBag : Graph := [.intersect true 0 0, .scan "seed"]
private def selfMinus : Graph := [.minus false 0 0, .scan "seed"]
private def nestedUnionDistinct : Graph :=
  [.union false 0 3, .union false 0 1, .scan "seed", .scan "outer", .scan "inner"]

#guard step setOpReuse selfIntersectBag == [.scan "seed"]
#guard eval extDB (step setOpReuse selfIntersectBag) == eval extDB selfIntersectBag
#guard eval extDB (step setOpReuse selfMinus) == []
#guard eval extDB (step setOpReuse nestedUnionDistinct) == eval extDB nestedUnionDistinct
#guard validate extSources (step setOpReuse nestedUnionDistinct) == some numSchema

-- 21. Multi-root diamond with two output roots carrying incompatible filters over a shared producer:
--     Root 0 filters col 0 = 42, Root 1 filters col 0 = 99, Root 2 reads raw shared recursion.
--     Ordered outputs and repeated root [0, 1, 0, 2] are proved exact!
private def incompatibleRootsDiamond : MultiRoot :=
  ⟨[.filter (.eq (.col 0) (.lit 42)) 1,
    .filter (.eq (.col 0) (.lit 99)) 0,
    .repeatUnion tenantSpec 0 1,
    .values pairSchema [[42, 1], [99, 1]],
    .scan "tenant_edges"],
   [0, 1, 0, 2]⟩

#guard (incompatibleRootsDiamond.rebuild predPushdownRule none).eval extDB ==
  incompatibleRootsDiamond.eval extDB
#guard incompatibleRootsDiamond.eval extDB ==
  [[[42, 1], [42, 2], [42, 3]],
   [[99, 1], [99, 5]],
   [[42, 1], [42, 2], [42, 3]],
   [[42, 1], [99, 1], [42, 2], [99, 5], [42, 3]]]
#guard incompatibleRootsDiamond.validate extSources ==
  some [pairSchema, pairSchema, pairSchema, pairSchema]

theorem incompatibleRootsDiamond_sound (db : DB) :
    (incompatibleRootsDiamond.rebuild predPushdownRule none).eval db =
      incompatibleRootsDiamond.eval db :=
  MultiRoot.rebuild_correct predPushdownRule none db incompatibleRootsDiamond

-- 22. Measurements: shared instructions, reuse counts, recomputation, retained outputs, and modeled cost.
private def isPlaceholder : Node → Bool
  | .values [] [] => true
  | _ => false

private def liveInstructionCount (g : Graph) : Nat :=
  (g.filter (!isPlaceholder ·)).length

private def scanCount (g : Graph) : Nat :=
  (g.filter fun | .scan _ => true | _ => false).length

private def consumerCounts (m : MultiRoot) : List Nat :=
  (List.range m.graph.length).map fun pos =>
    let rootUses := (m.roots.filter (· == pos)).length
    let nodeUses := (m.graph.zipIdx.map fun (n, idx) =>
      if idx < pos then (n.refs.filter (fun r => idx + 1 + r == pos)).length else 0).sum
    rootUses + nodeUses

private def sharedProducerCount (m : MultiRoot) : Nat :=
  ((consumerCounts m).filter (· > 1)).length

private def reuseCount (m : MultiRoot) : Nat :=
  ((consumerCounts m).map fun c => if c > 1 then c - 1 else 0).sum

private def diamondBefore : MultiRoot :=
  ⟨[.filter (.gt (.col 0) (.lit 1)) 1,
    .filter (.gt (.col 0) (.lit 1)) 2,
    .tableSpool 0,
    .scan "outer",
    .scan "outer"],
   [0, 1]⟩

private def diamondAfter : MultiRoot :=
  (diamondBefore.rebuild equivShareRule none).prune

-- Before sharing: 5 live instructions, 2 scans (recomputed), 0 shared producers, 0 reuse, 2 retained outputs.
#guard liveInstructionCount diamondBefore.graph == 5
#guard scanCount diamondBefore.graph == 2
#guard sharedProducerCount diamondBefore == 0
#guard reuseCount diamondBefore == 0
#guard diamondBefore.roots.length == 2

-- After equivShare + prune: 2 live instructions, 1 scan (no recomputation), 1 shared producer, 1 reuse, 2 retained outputs.
#guard liveInstructionCount diamondAfter.graph == 2
#guard scanCount diamondAfter.graph == 1
#guard sharedProducerCount diamondAfter == 1
#guard reuseCount diamondAfter == 1
#guard diamondAfter.roots.length == 2
#guard diamondAfter.eval extDB == diamondBefore.eval extDB

-- Modeled cost comparison: shared plan vs recomputed plan (and demand example for Owner 05).
private def reuseStats : Stats :=
  { rows := fun | "outer" => 500 | "inner" => 200 | "tenant_edges" => 1000 | _ => 10,
    selectivity := fun _ => 5000 }

private def recomputedUnion : Graph :=
  [.union true 0 2,
   .filter (.gt (.col 0) (.lit 1)) 0, .scan "outer",
   .filter (.gt (.col 0) (.lit 1)) 0, .scan "outer"]

#guard DAG.cost reuseStats {} (step equivShare recomputedUnion) <
  DAG.cost reuseStats {} recomputedUnion

end SummonDB.Tests.Rules.Reuse.Acceptance
