import SummonDB.Optimizer
import SummonDB.Storage.AdvancedJoin
import SummonDB.Verification.Coverage

/-!
# `col.colocated-shard` — colocated shard join and local aggregation

## GAP: no registered colocation / exchange-elimination rewrite exists

`col.colocated-shard` is **not** a registered optimizer rule and production has
no "eliminate the network `exchange` because the shards are colocated" rewrite:
the only shuffle rules are `physical.exchange` (stacked-exchange collapse and
exchange/sort fusion), `phys.shuffle-union` and `phys.shuffle-union-pushdown`,
all of which concern `union`, never bucket alignment. The IR also carries no
bucket count, hash function or shard-to-node placement metadata. So the topic's
"the optimizer removes the Exchange node" step cannot be contracted against a
real production rewrite, and `Verification.Evidence` is deliberately not
supplied for this topic.

## The real production primitive that IS contracted

`SummonDB.Storage.AdvancedJoin.Lookup.shards width partitions replicate p l r`
is the production distributed shard-join driver: it routes rows into
`partitions` buckets by `(hash (extractKey? keyCols row)).toNat % partitions`,
builds one `EquiIndex` per bucket, and reassembles by original row position.
The topic's colocation precondition is exactly the `replicate = false` case:
neither input is copied, each is bucketed only by its own routing key, and the
join is still exact — precisely because an equal non-NULL join key hashes to
the *same* bucket on both sides. That is the production realisation of "shard
join with no exchange": purely local per-shard joins.

The second half of the topic — local `GROUP BY` when the grouping key contains
the distribution key — is contracted on the production aggregation law
`Grouping.run` together with the partial-state algebra `AggState.init` /
`AggState.combinePartitions` / `AggState.finish`: per-shard partial states
combined equal the single-phase global grouping, so no partial/final shuffle is
needed. `AggState.multiPartition_sound` is the production theorem that makes
the combine collapse.

Contracted here: `shards_contract` (the driver's stored semantic equality),
`colocated_alignment` and `aggregate_aligns` (the routing guarantees),
`local_aggregate` (no-shuffle grouping), `regression` (independently stated
expected tables plus boundary controls: one shard, more shards than keys,
replicate mode, empty left/right inputs, a non-equi predicate and zero
partitions), `aggregate_expected` (explicit aggregation tables), and
`optimize_executes` / `optimized_results` (the sharded-join and
local-aggregation tables are reachable as an `OptimizationResult`, with
`execute = plan.eval`, the repeated root preserved and typed-schema results).
-/

namespace SummonDB.Tests.Coverage.ColColocatedShard
open SummonDB.Storage.AdvancedJoin SummonDB.Verification

/-! ### Fixtures -/

/-- Routing key column of both sides (`orders.order_id` / `lineitem.order_id`). -/
private def keyCols : List Nat := [0]

/-- Equi-join on the routing key: left `col 0` against right `col 0`. -/
private def joinPred : Pred := .eq (.col 0) (.col 1)

/-- Duplicate keys, a NULL key, and keys present on only one side. -/
private def leftRows : Table := [[1], [4], [4], [.null], [5], [9]]
private def rightRows : Table := [[1], [4], [1], [.null], [7]]

/-- Four shards: keys collide and the NULL key is routed but never joined. -/
private def shardCount : Nat := 4

/-- Independently stated expected output of the inner equi-join on the routing
    key: right keys 1 and 4 each match every duplicate on the left. -/
private def shardedJoin : Table := [[1, 1], [1, 1], [4, 4], [4, 4]]

/-- Independently stated expected output of the per-key (local) aggregation. -/
private def shardedAgg : Table := [[1, 1], [4, 2], [.null, 1], [5, 1], [9, 1]]

/-! ### The colocation guarantees -/

/-- Equal non-NULL join keys are routed to the same bucket on both sides, so a
    bucket-local join sees every matchable pair and no key must be shipped. -/
theorem colocated_alignment :
    ∀ (partitions : Nat) (a r : Row) (v : Cell),
      v ≠ .null →
      Row.atCol a 0 = v → Row.atCol r 0 = v →
      extractKey? keyCols a = some [v] ∧
      (hash (extractKey? keyCols a)).toNat % partitions =
        (hash (extractKey? keyCols r)).toNat % partitions := by
  intro partitions a r v hnull ha hr
  have hk : extractKey? keyCols a = some [v] := by
    simp [extractKey?, keyCols, Row.atCol, ha, hnull]
  have hk' : extractKey? keyCols r = some [v] := by
    simp [extractKey?, keyCols, Row.atCol, hr, hnull]
  refine ⟨hk, ?_⟩
  simp only [hk, hk']

/-- Bucket assignment depends only on the key, so equal keys always share one
    shard: a per-key group lives entirely on a single node. -/
theorem aggregate_aligns :
    ∀ (partitions : Nat) (x y : Row),
      extractKey? keyCols x = extractKey? keyCols y →
      (hash (extractKey? keyCols x)).toNat % partitions =
        (hash (extractKey? keyCols y)).toNat % partitions := by
  intro partitions x y h
  simp only [h]

/-! ### The production sharded-join driver reports its own semantic equality -/

/-- `Lookup.shards` only ever stores a table it has checked against the
    unsharded `joinRows` for its own stored operands, so the bucketed local
    joins reassemble to the global join result for every shard count. -/
theorem shards_contract :
    ∀ (width partitions : Nat) (replicate : Bool) (p : Pred) (l r : Table) (x : Lookup),
      Lookup.shards width partitions replicate p l r = some x →
      x.result = joinRows x.kind x.condition x.left x.right x.fetch := by
  intro width partitions replicate p l r x h
  unfold Lookup.shards at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · cases h
        rename_i hvalid
        exact hvalid

/-! ### The no-shuffle aggregation contract -/

/-- The per-shard slices of a table are a partition of that table. -/
private theorem shardSlices_flatMap (t : Table) :
    ((List.range shardCount).map fun b =>
        t.filter fun r =>
          (hash (extractKey? keyCols r)).toNat % shardCount == b).flatten = t := by
  rw [← List.filter_flatMap]
  · apply List.filter_eq_self.mpr
    intro r _
    refine List.any_eq_true.mpr ⟨(hash (extractKey? keyCols r)).toNat % shardCount,
      List.mem_range.mpr (Nat.mod_lt _ (by decide)), ?_⟩
    simp
  · intro r _
    refine List.any_eq_true.mpr ⟨(hash (extractKey? keyCols r)).toNat % shardCount,
      List.mem_range.mpr (Nat.mod_lt _ (by decide)), ?_⟩
    simp

/-- Shard-local partial aggregation combined across shards equals the
    single-phase `Grouping.run`: aggregation keyed on the distribution key needs
    no partial/final shuffle. -/
theorem local_aggregate (t : Table) (fn : Aggregate) :
    AggState.finish fn
        (AggState.combinePartitions fn
          ((List.range shardCount).map fun b =>
            AggState.init fn (t.filter fun r =>
              (hash (extractKey? keyCols r)).toNat % shardCount == b)))
      = fn.eval t := by
  rw [AggState.multiPartition_sound fn, shardSlices_flatMap]

/-! ### Independently stated expectations and boundary controls -/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem regression :
    -- the sharded join on the routing key, at the colocated shard count
    (Lookup.shards 1 shardCount false joinPred leftRows rightRows).map (·.result) =
        some shardedJoin ∧
    -- boundary: a single shard is trivially colocated
    (Lookup.shards 1 1 false joinPred leftRows rightRows).map (·.result) =
        some shardedJoin ∧
    -- boundary: more shards than distinct routing keys
    (Lookup.shards 1 5 false joinPred leftRows rightRows).map (·.result) =
        some shardedJoin ∧
    -- boundary: replicate mode copies the whole right side to every shard
    (Lookup.shards 1 shardCount true joinPred leftRows rightRows).map (·.result) =
        some shardedJoin ∧
    -- boundary: empty left input
    (Lookup.shards 1 shardCount false joinPred [] rightRows).map (·.result) = some [] ∧
    -- boundary: empty right input
    (Lookup.shards 1 shardCount false joinPred leftRows []).map (·.result) = some [] ∧
    -- boundary: a non-equi predicate is not routable and must be rejected
    Lookup.shards 1 shardCount false (.gt (.col 0) (.col 1)) leftRows rightRows = none ∧
    -- boundary: zero partitions must be rejected rather than mis-shard
    Lookup.shards 1 0 false joinPred leftRows rightRows = none := by
  decide

/-- The per-key aggregation matches the explicit expected table; global scalar
    aggregates, empty input and a NULL-free sum behave as stated. -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem aggregate_expected :
    Grouping.run {keys := [.col 0], calls := [{fn := .count}]} leftRows = shardedAgg ∧
    Grouping.run {keys := [], calls := [{fn := .count}]} leftRows = [[.num 6]] ∧
    Grouping.run {keys := [], calls := [{fn := .count}]} [] = [[.num 0]] ∧
    (AggState.finish (.sum (.col 0)) (AggState.init (.sum (.col 0)) [])) = none ∧
    (AggState.finish .count (AggState.init .count leftRows)) = some 6 := by
  decide

/-! ### Reaching the outputs through `Optimizer.optimize` -/

private def sources : Schemas := fun _ => some [.number]

private def data : DB := fun n => if n == "orders" then leftRows else rightRows

/-- Join root, shared scans, and a repeated root (duplicates preserved). -/
private def plan : MultiRoot :=
  ⟨[.join .inner joinPred 1 2, .scan "orders", .scan "lineitem"], [0, 2, 0]⟩

/-- Local per-distribution-key aggregation root, mirroring
    `GROUP BY o.customer_id` when the grouping key is the distribution key. -/
private def aggPlan : MultiRoot :=
  ⟨[.aggregate {keys := [.col 0], calls := [{fn := .count}]} 1,
    .scan "orders"], [0, 0]⟩

private def opt : Optimizer :=
  { stats := {rows := fun _ => 100, selectivity := fun _ => 1000} }

private def request (m : MultiRoot) (strategy : Strategy) : OptimizationRequest :=
  { plan := m, sources := sources, strategy := strategy }

/-- Every optimized result executes the semantic plan exactly, keeps the typed
    schema contract, and validates like the input plan. -/
theorem optimize_executes :
    ∀ (m : MultiRoot) (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request m strategy)),
      db.Conforms (request m strategy).sources →
      r.execute db backend = m.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas ∧
      r.plan.validate (request m strategy).sources =
        m.validate (request m strategy).sources := by
  intro m strategy db backend r hd
  refine ⟨r.execute_correct db backend, ?_, r.typed⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

private def check (m : MultiRoot) (strategy : Strategy) (expected : List Table) : Bool := Id.run do
  let some r := opt.optimize (request m strategy) | return false
  return r.plan.roots == m.roots &&
    r.execute data {} == expected && r.execute data {} == m.eval data &&
    r.plan.validate sources == m.validate sources

#guard check plan .exact [shardedJoin, rightRows, shardedJoin]
#guard check plan (.bounded 1) [shardedJoin, rightRows, shardedJoin]
#guard check plan (.hep 1) [shardedJoin, rightRows, shardedJoin]
#guard check aggPlan .exact [shardedAgg, leftRows, shardedAgg]
#guard check aggPlan (.bounded 1) [shardedAgg, leftRows, shardedAgg]
#guard check aggPlan (.hep 1) [shardedAgg, leftRows, shardedAgg]

/-- The optimized plans execute exactly the hand-computed sharded-join and
    local-aggregation tables; an empty root list stays empty. -/
theorem optimized_results :
    ((opt.optimize (request plan .exact)).map (fun r => r.execute data {})) =
        some [shardedJoin, rightRows, shardedJoin] ∧
    ((opt.optimize (request aggPlan .exact)).map (fun r => r.execute data {})) =
        some [shardedAgg, leftRows, shardedAgg] ∧
    ((opt.optimize (request ⟨plan.graph, []⟩ .exact)).map (fun r => r.execute data {})) =
        some [] := by
  decide

end SummonDB.Tests.Coverage.ColColocatedShard
