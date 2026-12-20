import SummonDB.Optimizer
import SummonDB.Rules.Aggregate.Partial
import SummonDB.Rules.Aggregate.UnionPushdown
import SummonDB.Rules.SetOperation.Distribute
import SummonDB.Verification.Coverage

/-!
# `phys.partitionwise` — partition-wise join and aggregation

-- GAP: no production rewrite rule is registered under the topic id `phys.partitionwise`
-- (nor does `standardRegistry.rules` contain any partition-aware join or aggregate rule).
-- `summonDB.DAG.physicalFamily` registers only `physical.exchange`,
-- `physical.shuffle-union` and `phys.shuffle-union-pushdown`; the aggregate family registers
-- `agg.two-phase` / `aggregate.union-pushdown`. No `Verification.Evidence` entry is emitted
-- for this topic. The test below pins the *closest real production primitives*:

  * **aggregate per partition, no final merge / partial aggregate then combine** —
    `SummonDB.AggState.combinePartitions` and `AggState.multiPartition_sound`
    (`SummonDB/Rules/Aggregate/Partial.lean`), plus
    `SummonDB.DAG.Grouping.run_unionAll_pushdown`
    (`SummonDB/Rules/Aggregate/UnionPushdown.lean`), which computes an aggregate on each
    partition of a `UNION ALL` and rolls the partials up with `Grouping.finalRollup`.

  * **partition-wise join** — a join of two tables partitioned the same way decomposes into
    a union of the per-partition-pair joins; proved over the real `joinRows` semantics via
    the production `joinRows_union_left` decomposition.

All expected tables are written out explicitly rather than derived by `eval`.
-/

namespace SummonDB.Tests.Coverage.PhysPartitionwise

open SummonDB DAG Verification

/-! ## 0. Real registration facts (topic catalogue vs registered rule ids) -/

-- The topic id is in the audited coverage inventory, but no production rule carries it.
#guard Verification.topics.contains "phys.partitionwise"
#guard (standardRegistry.rules.map (·.id)).filter
  (fun id => ["phys.partitionwise", "partitionwise", "physical.partitionwise"].contains id) == []

-- The production physical family is exactly the three production ids.
#guard (physicalFamily.map (·.id)) = ["physical.exchange", "physical.shuffle-union",
  "phys.shuffle-union-pushdown"]
#guard !(physicalFamily.map (·.id)).contains "phys.partitionwise"

/-! ## 1. Aggregate per partition and combine (`AggState`)

`AggState.combinePartitions` folds the independent partition partial states with
`AggState.merge` and finalizes with `AggState.finish`, so no repartitioning is needed. -/

/-- Partitions of an `orders`-style numeric table with NULLs and duplicates. -/
private def pa : Table := [[1], [.null], [4], [4]]
private def pb : Table := [[1], [7]]
private def pc : Table := [[.null], [1]]

def parts : List Table := [pa, pb, pc]

/-- Explicit expected multi-partition results (written out, not derived by `eval`). -/
def expectedSum : Option ℚ := some 18      -- 1 + 4 + 4 + 1 + 7 + 1
def expectedAvg : Option ℚ := some (18 / 6)
def expectedCount : Option ℚ := some 7     -- all rows, including NULL rows
def expectedMin : Option ℚ := some 1
def expectedMax : Option ℚ := some 7
def expectedCountExpr : Option ℚ := some 5 -- non-null numeric values

#guard AggState.finish (.sum (.col 0))
    (AggState.combinePartitions (.sum (.col 0)) parts) == expectedSum
#guard AggState.finish (.avg (.col 0))
    (AggState.combinePartitions (.avg (.col 0)) parts) == expectedAvg
#guard AggState.finish .count
    (AggState.combinePartitions .count parts) == expectedCount
#guard AggState.finish (.min (.col 0))
    (AggState.combinePartitions (.min (.col 0)) parts) == expectedMin
#guard AggState.finish (.max (.col 0))
    (AggState.combinePartitions (.max (.col 0)) parts) == expectedMax
#guard AggState.finish (.countExpr (.col 0))
    (AggState.combinePartitions (.countExpr (.col 0)) parts) == expectedCountExpr

-- Boundary: empty partitions, NULL-only partitions, duplicates, order of partitions.
#guard AggState.finish (.sum (.col 0)) (AggState.combinePartitions (.sum (.col 0)) [[], []]) == none
#guard AggState.finish (.avg (.col 0))
    (AggState.combinePartitions (.avg (.col 0)) [[[.null]], []]) == none
#guard AggState.finish .count (AggState.combinePartitions .count [[], []]) == some 0
#guard AggState.finish (.min (.col 0)) (AggState.combinePartitions (.min (.col 0)) [[], []]) == none
#guard AggState.finish (.max (.col 0)) (AggState.combinePartitions (.max (.col 0)) [[], []]) == none
#guard AggState.finish .count (AggState.combinePartitions .count [[], [[1]]]) == some 1
#guard AggState.finish (.sum (.col 0))
    (AggState.combinePartitions (.sum (.col 0)) [[[.null]], [[.null]]]) == none
-- Duplicates are counted, not deduplicated.
#guard AggState.finish (.sum (.col 0))
    (AggState.combinePartitions (.sum (.col 0)) [[[4], [4]], [[4]]]) == some 12
-- Partition order does not matter for the commutative merge.
#guard AggState.finish (.sum (.col 0))
    (AggState.combinePartitions (.sum (.col 0)) [[[4], [4]], [[4]]]) ==
  AggState.finish (.sum (.col 0))
    (AggState.combinePartitions (.sum (.col 0)) [[[4]], [[4], [4]]])

/-- Production soundness: the combined state over all partitions equals the whole table. -/
theorem combined_eq_whole (a : Aggregate) (ps : List Table) :
    AggState.finish a (AggState.combinePartitions a ps) = a.eval ps.flatten :=
  AggState.multiPartition_sound a ps

/-- Two-partition form: the partial states of the two partitions merge to the whole. -/
theorem two_partitions_merge (a : Aggregate) (xs ys : Table) :
    AggState.finish a (AggState.merge (AggState.init a xs) (AggState.init a ys)) =
      a.eval (xs ++ ys) := by
  rw [← AggState.init_append, AggState.finish_init]

/-- Explicit two-partition boundary checks, including the empty and NULL-only cases. -/
theorem two_partition_explicit :
    AggState.finish (.sum (.col 0))
      (AggState.merge (AggState.init (.sum (.col 0)) [[4], [1]])
        (AggState.init (.sum (.col 0)) [[1], [7]])) = some 13 ∧
    AggState.finish (.avg (.col 0))
      (AggState.merge (AggState.init (.avg (.col 0)) [[4], [1]])
        (AggState.init (.avg (.col 0)) [[1], [7]])) = some (13 / 4) ∧
    AggState.finish (.sum (.col 0))
      (AggState.merge (AggState.init (.sum (.col 0)) [])
        (AggState.init (.sum (.col 0)) [])) = none ∧
    AggState.finish (.countExpr (.col 0))
      (AggState.merge (AggState.init (.countExpr (.col 0)) [[.null]])
        (AggState.init (.countExpr (.col 0)) [[.null]])) = some 0 := by decide

/-! ## 2. Aggregate pushed into `UNION ALL` partitions and rolled up -/

/-- A grouped aggregate whose grouping key contains the partition key, with decomposable
calls (`count`, `sum`) — exactly the production eligibility predicate. -/
private def groupedSpec : Grouping :=
  { keys := [.col 0], calls := [{fn := .count}, {fn := .sum (.col 0)}] }

/-- The `GROUPING SETS` form is still pushable (`sets` is honoured). -/
private def groupedSetsSpec : Grouping :=
  { keys := [.col 0], sets := some [[0]], calls := [{fn := .count}] }

/-- Global aggregate: per-partition partial states plus one final rollup. -/
private def globalSpec : Grouping := { calls := [{fn := .count}, {fn := .sum (.col 0)}] }

-- Guard predicate is the production one, `Grouping.pushableThroughUnionAll`.
#guard groupedSpec.pushableThroughUnionAll = true
#guard groupedSetsSpec.pushableThroughUnionAll = true
#guard globalSpec.pushableThroughUnionAll = true
-- Non-decomposable calls are refused: AVG and DISTINCT.
#guard ({ keys := [.col 0], calls := [{fn := .avg (.col 0)}] } : Grouping)
    .pushableThroughUnionAll = false
#guard ({ keys := [.col 0], calls := [{fn := .sum (.col 0), distinct := true}] } : Grouping)
    .pushableThroughUnionAll = false
-- A partial rollup over an explicit empty grouping set is also refused.
#guard ({ keys := [], calls := [{fn := .sum (.col 0), distinct := true}] } : Grouping)
    .pushableThroughUnionAll = false

/-- Production rollup: `spec.run` over the concatenated partitions equals the final rollup
of the per-partition results. -/
theorem partition_agg_rollup (spec : Grouping)
    (h : spec.pushableThroughUnionAll = true) (xs ys : Table) :
    spec.finalRollup.run (spec.run xs ++ spec.run ys) = spec.run (xs ++ ys) :=
  spec.run_unionAll_pushdown h xs ys

-- Explicit per-partition and combined outputs for `groupedSpec`:
-- left partition `[[1],[4],[.null],[4]]`, right partition `[[1],[7]]`.
def unionRows : Table := [[1], [4], [.null], [4], [1], [7]]
def expectedGrouped : Table := [[1, 2, 2], [4, 2, 8], [.null, 1, .null], [7, 1, 7]]
def expectedPartX : Table := [[1, 1, 1], [4, 2, 8], [.null, 1, .null]]
def expectedPartY : Table := [[1, 1, 1], [7, 1, 7]]

theorem grouped_partition_explicit :
    groupedSpec.run [[1], [4], [.null], [4]] = expectedPartX ∧
    groupedSpec.run [[1], [7]] = expectedPartY ∧
    groupedSpec.run unionRows = expectedGrouped ∧
    groupedSpec.finalRollup.run
      (groupedSpec.run [[1], [4], [.null], [4]] ++ groupedSpec.run [[1], [7]]) =
      expectedGrouped := by decide

/-- Global aggregate: partition-local partial aggregate then one rollup. -/
theorem global_partition_explicit :
    globalSpec.run [[1], [4], [.null], [4]] = [[3, 9]] ∧
    globalSpec.run [[1], [7]] = [[2, 8]] ∧
    globalSpec.run unionRows = [[5, 17]] ∧
    globalSpec.finalRollup.run
      (globalSpec.run [[1], [4], [.null], [4]] ++ globalSpec.run [[1], [7]]) = [[5, 17]] := by
  decide

/-- Empty and NULL-only partitions keep the rollup invariant exactly. -/
theorem partition_empty_and_null :
    groupedSpec.finalRollup.run (groupedSpec.run [] ++ groupedSpec.run [[.null]]) =
      groupedSpec.run [[.null]] ∧
    groupedSpec.run [[.null]] = [[.null, 1, .null]] ∧
    globalSpec.finalRollup.run (globalSpec.run [] ++ globalSpec.run []) =
      globalSpec.run [] ∧
    globalSpec.run [] = [[0, .null]] ∧
    groupedSpec.run [] = [] := by decide

/-- `GROUPING SETS` form: the same rollup identity holds. -/
theorem sets_partition_explicit :
    groupedSetsSpec.finalRollup.run
        (groupedSetsSpec.run [[1], [4], [.null], [4]] ++ groupedSetsSpec.run [[1], [7]]) =
      groupedSetsSpec.run unionRows ∧
    groupedSetsSpec.run unionRows = [[1, 2], [4, 2], [.null, 1], [7, 1]] := by decide

/-! ## 3. Partition-wise join: the join decomposes into per-partition-pair joins -/

/-- Production distributivity of `joinRows` over a `UNION ALL`-style left input:
`joinRows k p (X ++ Y) R = joinRows k p X R ++ joinRows k p Y R`. -/
theorem joinRows_distributes_left (k : JoinKind) (hk : distributiveJoin k = true)
    (p : Pred) (X Y R : Table) :
    joinRows k p (X ++ Y) R = joinRows k p X R ++ joinRows k p Y R :=
  joinRows_union_left k hk p X Y R

/-- Explicit partition data: `l` = partition 0 ⧺ partition 1, `r` is one shared table. -/
def jp0 : Table := [[1], [4], [4]]
def jp1 : Table := [[7], [.null]]
def jq0 : Table := [[1], [4]]
def jq1 : Table := [[7], [1]]

def joinKey : Pred := .eq (.col 0) (.col 1)

def expectedPair0 : Table := [[1, 1], [4, 4], [4, 4]]
def expectedPair1 : Table := [[7, 7]]
def expectedAll : Table := [[1, 1], [4, 4], [4, 4], [7, 7]]

theorem partitionwise_inner_explicit :
    joinRows .inner joinKey jp0 jq0 = expectedPair0 ∧
    joinRows .inner joinKey jp1 jq1 = expectedPair1 ∧
    joinRows .inner joinKey (jp0 ++ jp1) (jq0 ++ jq1) =
      joinRows .inner joinKey jp0 jq0 ++ joinRows .inner joinKey jp1 jq1 ∧
    joinRows .inner joinKey (jp0 ++ jp1) (jq0 ++ jq1) = expectedAll := by decide

/-- Semi and anti joins keep the same decomposition; NULL keys never match. -/
theorem partitionwise_semi_anti_explicit :
    joinRows .semi joinKey jp0 jq0 = [[1], [4], [4]] ∧
    joinRows .semi joinKey jp1 jq1 = [[7]] ∧
    joinRows .semi joinKey (jp0 ++ jp1) (jq0 ++ jq1) = [[1], [4], [4], [7]] ∧
    joinRows .anti joinKey jp0 jq0 = [] ∧
    joinRows .anti joinKey jp1 jq1 = [[.null]] ∧
    joinRows .anti joinKey (jp0 ++ jp1) (jq0 ++ jq1) = [[.null]] := by decide

/-- Left outer join is distributive too, and the decomposition is exact. -/
theorem partitionwise_left_explicit :
    distributiveJoin (.left 1) = true ∧
    joinRows (.left 1) joinKey jp0 jq0 = [[1, 1], [4, 4], [4, 4]] ∧
    joinRows (.left 1) joinKey jp1 jq1 = [[7, 7], [.null, .null]] ∧
    joinRows (.left 1) joinKey (jp0 ++ jp1) (jq0 ++ jq1) =
      [[1, 1], [4, 4], [4, 4], [7, 7], [.null, .null]] := by decide

/-- Non-distributive kinds are excluded by the production guard: their unmatched-partition
padding cannot be decomposed pair-wise. -/
theorem right_full_not_distributive :
    distributiveJoin (.right 1) = false ∧ distributiveJoin (.full 1 1) = false := by decide

/-- Joining empty partitions is empty, and a NULL key never matches (three-valued equality),
so no row escapes a mismatched bucket. -/
theorem partitionwise_empty :
    joinRows .inner joinKey ([] : Table) jq0 = ([] : Table) ∧
    joinRows .inner joinKey [[.null]] [[.null]] = ([] : Table) ∧
    joinRows .semi joinKey [[.null]] [[.null]] = ([] : Table) := by decide

/-! ## 4. Real optimizer path: the registered UNION ALL aggregate rule on
partition-shaped plans -/

private def pSchem : Schemas := fun _ => some [.number]

private def pData : DB := fun name =>
  if name == "orders" then [[1], [4], [.null], [4]] else [[1], [7]]

-- `agg.two-phase` carries the production rule `aggUnionPushdownRule`
-- (`aggregate.union-pushdown`) that pushes a decomposable aggregate into a `UNION ALL`.
private def unionAggPlan : MultiRoot :=
  ⟨[.aggregate groupedSpec 0, .union true 0 1, .scan "orders", .scan "payments"],
   [0, 2, 0]⟩

private def unionAggOut : Table := [[1, 2, 2], [4, 2, 8], [.null, 1, .null], [7, 1, 7]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem unionAgg_registered :
    "aggregate.union-pushdown" ∈ standardRegistry.rules.map (·.id) := by decide

theorem unionAgg_guard :
    unionAggPlan.validate pSchem =
        some [[.number, .number, .number], [.number], [.number, .number, .number]] ∧
    unionAggPlan.eval pData = [unionAggOut, pData "orders", unionAggOut] := by decide

/-- The union aggregate keeps its result under the real optimizer at every strategy, and
the disabled variant reproduces the baseline objective exactly. -/
private def checkUnionAgg (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let opt : Optimizer := { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 } }
  let req : OptimizationRequest :=
    { plan := unionAggPlan, sources := pSchem, strategy,
      disabled := if enabled then [] else ["aggregate.union-pushdown", "agg.two-phase"] }
  let some r := opt.optimize req | return false
  return r.execute pData == [unionAggOut, pData "orders", unionAggOut] &&
    r.plan.validate pSchem ==
      some [[.number, .number, .number], [.number], [.number, .number, .number]] &&
    (if enabled then r.cost ≤ opt.objective unionAggPlan
     else r.cost == opt.objective unionAggPlan)

#guard checkUnionAgg .exact true
#guard checkUnionAgg (.bounded 1) true
#guard checkUnionAgg (.hep 1) true
#guard checkUnionAgg .exact false

/-- `aggUnionPushdownRule` really fires on the partition-shaped `UNION ALL` aggregate: it
yields a changed plan with a rollup above per-branch aggregates, preserving evaluation and
validation for every database. -/
private def offersUnionPushdown : Bool := Id.run do
  let some p := CertifiedPlan.check pSchem (.single unionAggPlan.graph) | return false
  return (aggUnionPushdownRule.offer p.val).any fun a =>
    a.output.dag != unionAggPlan.graph &&
    a.output.dag.eval pData == unionAggPlan.graph.eval pData &&
    a.output.dag.validate pSchem == unionAggPlan.graph.validate pSchem

#guard offersUnionPushdown

/-- Non-vacuity of the guard: the rule refuses a non-decomposable (AVG) aggregate. -/
private def refusesAvg : Bool := Id.run do
  let g : Graph := [.aggregate { keys := [.col 0], calls := [{fn := .avg (.col 0)}] } 0,
    .union true 0 1, .scan "orders", .scan "payments"]
  let some p := CertifiedPlan.check pSchem (.single g) | return false
  return (aggUnionPushdownRule.offer p.val).isEmpty

#guard refusesAvg

end SummonDB.Tests.Coverage.PhysPartitionwise
