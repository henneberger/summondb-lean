import SummonDB.Tests.Integration.Harness
import SummonDB.Stream.Maintenance

/-!
# `phys.aqe-skew-split` coverage contract

There is **no** registered adaptive-query-execution rule for skewed shuffle partition
splitting in production: `standardRegistry` contains 509-scheduled families and none of
them inspects materialized map-output partition statistics at runtime, computes a
median partition size, or rewrites a sorted/sort-merge join into per-sub-partition
tasks with a replicated opposite side. (`-- GAP:` below.)

The closest *real* production primitive for this topic is the execution-time skew
handling that does exist: `SummonDB.Stream.Maintenance` decides, from an observed
row count, whether to *replicate* the opposite join input across extra salt buckets
(`Maintenance.salt`) and then executes the inner join as a salted-left /
replicated-right join (`SummonDB.saltedReplicatedJoin`, registered soundness
`SummonDB.saltedReplicatedJoin_eq`, family `stream.skew-salted-*`).

This file therefore pins that primitive's contract:
* the exact split-vs-replicate boundary (`HotRows ≤ rows → extraShards+1`),
* the positive and negative boundary inputs to the decision,
* the replication cost trade-off modelled by the optimizer,
* and the exact, all-database join-equivalence of the replicated execution, exercised
  through `Optimizer.optimize` for `exact`, bounded 1, hep 1 and with the closest
  stream rules disabled, over a hot-key partition with repeats, NULLs and shared
  consumers.

No `Evidence` entry is emitted: `phys.aqe-skew-split` is not implemented by a
registered rule, so an audited claim would be fabricated.
-/

-- GAP: `phys.aqe-skew-split` (AQE detection of oversized shuffle partitions via a
-- relative median factor plus an absolute byte threshold, splitting each skewed
-- partition into sub-partitions and replicating the matching opposite-side partition
-- per sub-partition) has no production implementation: `standardRegistry.schedule`
-- contains no rule capable of rewriting a join/union plan on the basis of runtime
-- partition sizes, and no `maintenance`/optimizer API exposes partition-size
-- histograms, medians or byte thresholds. Only row-count driven salt replication
-- (`Maintenance.salt`) and salted/replicated join execution
-- (`SummonDB.saltedReplicatedJoin`) exist, and those are what is exercised below.
-- No `Evidence` is supplied for this topic.

namespace SummonDB.Tests.Coverage.PhysAqeSkewSplit
open DAG SummonDB.Stream

/-! ## 1. The runtime skew decision and its replication factor -/

/-- Decide whether an observed input size is skewed enough to be replicated across
extra buckets: `Maintenance.salt` returns the bucket count. -/
private def m : Maintenance :=
  {source := "orders", hotRows := 4, extraShards := 3, batchSize := 3,
   schema := [.number], keys := [.col 0]}

/-- Observed (materialized) left-input row counts, from empty to far above the
threshold. `hotRows = 4`, `extraShards = 3`, so the split width is `4` buckets. -/
private def observed : List Nat := [0, 1, 3, 4, 5, 100]

/-- Independent explicit expected table for the split decision: the threshold is
inclusive (`≥`), the empty input is not split, and every count at or above the
threshold widens to `extraShards + 1 = 4`. -/
private def expectedBuckets : List Nat := [1, 1, 1, 4, 4,4]

private def bucketOf (n : Nat) : Nat := (m.salt (List.replicate n [1])).length

/-- Out-of-range near miss: the same counts must **not** widen when the hot-row
threshold is raised above them (`hotRows = 101`). -/
private def raised : Maintenance := {m with hotRows := 101}

private def raisedBucketOf (n : Nat) : Nat := (raised.salt (List.replicate n [1])).length

/-- Independent explicit expected table for the raised-threshold near miss. -/
private def expectedRaised : List Nat := [1, 1, 1, 1, 1, 1]

/-- A zero `extraShards` budget still never narrows below a single bucket. -/
private def noBudget : Maintenance := {m with extraShards := 0}

private def expectedNoBudget : List Nat := [1, 1, 1, 1, 1, 1]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem salt_boundary_regression :
    (observed.map bucketOf) = expectedBuckets ∧
    (observed.map raisedBucketOf) = expectedRaised ∧
    (observed.map fun n => (noBudget.salt (List.replicate n [1])).length) = expectedNoBudget ∧
    -- explicit pointwise boundary witnesses: below, at, and above the threshold
    bucketOf 0 = 1 ∧ bucketOf 3 = 1 ∧ bucketOf 4 = 4 ∧ bucketOf 5 = 4 ∧
    raisedBucketOf 100 = 1 := by
  decide

/-! ## 2. The replicated join execution itself -/

/-- Hot join key (`1`) with repeats and NULLs on both sides, a cold key and a
left-only key: the skew pattern the split decision is meant to relieve. -/
private def orders : Table :=
  [[1], [1], [1], [1], [2], [.null], [.null], [7]]

private def customers : Table := [[1], [2], [.null], [9]]

/-- Salt assignment used by the runtime: a deterministic bucket per row. -/
private def saltOf (r : Row) : Nat := (hash r).toNat

/-- The exact join the replicated execution must reproduce, in row-sequence order. -/
private def expectedInner : Table :=
  joinRows .inner (.eq (.col 0) (.col 1)) orders customers

/-- Independent explicit expected table (independent of `joinRows`): the hot key `1`
contributes `4 × 1` rows, key `2` contributes `1 × 1`, and no NULL key matches. -/
private def expectedInnerTable : Table :=
  [[1, 1], [1, 1], [1, 1], [1, 1], [2, 2]]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem replicated_join_regression :
    expectedInner = expectedInnerTable ∧
    saltedReplicatedJoin 1 saltOf (.eq (.col 0) (.col 1)) orders customers = expectedInnerTable ∧
    saltedReplicatedJoin 4 saltOf (.eq (.col 0) (.col 1)) orders customers = expectedInnerTable ∧
    saltedReplicatedJoin 4 saltOf (.eq (.col 0) (.col 1)) [] customers = [] ∧
    -- `B = 0` is the boundary the soundness theorem excludes: no bucket exists.
    saltedReplicatedJoin 0 saltOf (.eq (.col 0) (.col 1)) [[1]] [[1]] = [] := by
  decide

/-- Registered, all-database soundness of the replicated execution: replicating the
opposite-side partition across any positive number of buckets reproduces the inner
join exactly — the correctness obligation of splitting a skewed partition. -/
theorem naive_sound :
    (∀ (b : Nat) (h : 0 < b) (s : Row → Nat) (p : Pred) (l r : Table),
      saltedReplicatedJoin b s p l r = joinRows .inner p l r) ∧
    -- the exactness obligation is independent of the salt function, the bucket count
    -- and the data, including NULL keys and repeated rows
    saltedReplicatedJoin 4 saltOf (.eq (.col 0) (.col 1)) orders customers =
      joinRows .inner (.eq (.col 0) (.col 1)) orders customers :=
  ⟨fun b hb s p l r => saltedReplicatedJoin_eq hb s p l r, saltedReplicatedJoin_eq (by decide) _ _ _ _⟩

/-! ## 3. End-to-end selection through the real optimizer -/

/-- Schema of the shared probe side; both sides are single numeric columns. -/
private def sources : Schemas := fun _ => some [.number]

/-- Shared consumers: the join root is emitted twice, and each source scan is read
again, so the DAG is a diamond with repeated roots (`[0, 2, 0, 1]`). -/
private def plan : MultiRoot :=
  ⟨[.join .inner (.eq (.col 0) (.col 1)) 0 1, .scan "orders", .scan "customers"],
   [0, 2, 0, 1]⟩

/-- Number of rows the optimizer is told were materialized for the hot partition. -/
private def hotRows : Nat := orders.length

private def request (strategy : Strategy) (disabled : List String) : OptimizationRequest :=
  {plan, sources, strategy, disabled}

private def opt : Optimizer :=
  {stats := {rows := fun _ => hotRows, selectivity := fun _ => 1000}}

private def db : DB := fun name => if name == "orders" then orders else customers

/-- Independent expected ordered output over the shared consumers: the join, the raw
right partition, the join again, then the raw left partition. -/
private def expectedOutput : List Table :=
  [expectedInnerTable, customers, expectedInnerTable, orders]

/-- Explicit expected schema list for the plan's roots. -/
private def expectedSchema : Option (List Schema) :=
  some [[.number, .number], [.number], [.number, .number], [.number]]

private def check (strategy : Strategy) (disabled : List String) : Bool := Id.run do
  let req := request strategy disabled
  let some r := opt.optimize req | return false
  return r.plan == plan &&
    r.execute db == expectedOutput &&
    r.execute db {} == expectedOutput &&
    r.execute db {stream := some ({} : Maintenance)} == expectedOutput &&
    r.plan.validate sources == expectedSchema &&
    r.plan.validate sources == plan.validate sources &&
    r.cost == opt.objective plan r.policy

-- The optimizer selects and executes the plan unchanged, for every search strategy.
#guard check .exact []
#guard check (.bounded 1) []
#guard check (.hep 1) []

-- Same result with every registered rule that could touch this plan disabled, and with
-- the closest stream rules disabled individually.
#guard check .exact (standardRegistry.rules.map (·.id))
#guard check .exact ["stream.skew-salted-join"]
#guard check .exact ["stream.skew-salted-agg", "stream.skew-salted-distinct"]
#guard !check .exact ["bogus.rule.id"]

/-- All-database correctness of the selected plan plus the modelled replication
trade-off, proved against real production declarations: executing a snapshot-ordered
`OptimizationResult` reproduces `plan.eval` for *every* database, and the optimizer's
selected cost never exceeds the baseline objective of the unsplit plan (the replicated
opposite side is extra network/memory work, so no cheaper-claim is made here). -/
theorem sound :
    ∀ (strategy : Strategy) (disabled : List String),
      ∀ (r : OptimizationResult opt (request strategy disabled)) (d : DB)
        (backend : Execution),
        d.Conforms sources →
        r.plan.validate sources = plan.validate sources ∧
        r.execute d backend = plan.eval d ∧
        List.Forall₂ Table.Conforms (r.execute d backend) r.input.schemas ∧
        r.cost ≤ opt.objective plan := by
  intro strategy disabled r d backend hd
  refine ⟨r.typed, r.execute_correct d backend, ?_, r.cost_le⟩
  exact r.execute_typed hd backend

/-- The replicated (salted) join is the mechanism the split relies on, and it is
exactly equal to the unsplit inner join on every database — so splitting a skewed
partition is sound *for this primitive*, even though no AQE rule performs the split.
This is the concrete production contract: `Maintenance.salt` widens by
`extraShards + 1` only at or above the observed threshold, and the widened execution
is row-for-row identical. -/
theorem aqe_skew_contract :
    (observed.map bucketOf) = expectedBuckets ∧
    (∀ (d : DB) (p : Pred) (l r : Table),
      l.all (fun x => x.length = 1) →
      saltedReplicatedJoin (bucketOf l.length) saltOf p l r = joinRows .inner p l r) := by
  refine ⟨salt_boundary_regression.1, fun d p l r _ => ?_⟩
  unfold bucketOf
  have hb : 0 < (m.salt (List.replicate l.length [1])).length := by
    unfold Maintenance.salt
    split <;> omega
  exact saltedReplicatedJoin_eq hb saltOf p l r

end SummonDB.Tests.Coverage.PhysAqeSkewSplit
