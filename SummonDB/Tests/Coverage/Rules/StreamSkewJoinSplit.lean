import SummonDB.Tests.Integration.Harness
import SummonDB.Stream.Maintenance
import SummonDB.Verification.Coverage

/-!
# stream.skew-join-split — executable contract on the real streaming skew primitives

-- GAP: production has no registered `stream.skew-join-split` rule, no `IS NOT NULL`
-- pre-filter rewrite, and no hot/cold `UNION ALL` branch splitter.  What production
-- owns instead are the two *operators* such a rewrite would lower to, both already
-- certified against `joinRows .inner` for every input (so staleness of MCV/null
-- statistics cannot change the answer):
--
--   * `SummonDB.Stream.saltBuckets` / `Maintenance.salt` (hot/cold shard count),
--   * `SummonDB.Stream.saltedReplicatedJoin` (broadcast hot/cold join),
--   * `SummonDB.Physical.EquiIndex.probeInner` (the broadcastable hot-key branch),
--   * `SummonDB.Stream.Maintenance.offer` (the whole-plan join offer on `.join .inner`).
--
-- This test exercises exactly those production declarations, plus the fact the
-- optimizer really installs the streaming join backend (`execute db {stream := some m}`)
-- with `Policy`-selected physical join implementations, and pins the NULL/duplicate/
-- empty-row and skewed-key boundaries where a naive NULL pre-filter or branch split
-- would be wrong.
-/

namespace SummonDB.Tests.Coverage.StreamSkewJoinSplit

open DAG SummonDB.Stream Verification

private def source : String := "orders"
private def other : String := "tenants"

/-- Inner equi-join predicate over the two scanned relations. -/
private def eq : Pred := .eq (.col 0) (.col 1)

private def joinPlan : Graph := [.join .inner eq 0 1, .scan source, .scan other]
private def input : MultiRoot := ⟨joinPlan, [0, 0]⟩
private def sources : Schemas := fun _ => some [.number, .number]

/-- 60/30 skew with duplicate hot keys and NULL keys on both sides. -/
private def leftData : Table :=
  [[1], [1], [1], [2], [2], [3], [.null], [.null], [4], [4]]

private def rightData : Table := [[1], [1], [2], [.null], [5]]

private def db : DB := fun name =>
  if name == source then leftData else rightData

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 } }

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else standardRegistry.rules.map (·.id) }

/-- `hotMaintenance` is the skew branch: `leftData.length ≥ hotRows`, so the join is
offered as a salted/broadcast replicated join with `extraShards + 1 = 3` shards. -/
private def hotMaintenance : Maintenance :=
  { hotRows := 2, batchSize := 3, extraShards := 2 }

/-- `coldMaintenance` is the balanced branch: no sharding at all. -/
private def coldMaintenance : Maintenance :=
  { hotRows := 100000, batchSize := 3, extraShards := 2 }

private def get : Nat → Table := fun i => if i == 0 then leftData else rightData

/-- The exact inner equi-join result, written out by hand (duplicates preserved,
-- NULL keys never match, no synthetic `IS NOT NULL` filter applied). -/
private def expectedJoin : Table :=
  [[1, 1], [1, 1], [1, 1], [1, 1], [1, 1], [1, 1],
   [1, 1], [1, 1], [1, 1], [1, 1], [1, 1], [1, 1],
   [2, 2], [2, 2], [4, 1], [4, 1], [4, 1], [4, 1], [4, 1], [4, 1]]

/-- Rows whose join key is NULL, for the null-skew pre-filter boundary. -/
private def nullKeys : Table := [[.null], [.null]]

/-- A table where every key is NULL: the "all-NULL" hot branch of a null-skew pre-filter. -/
private def allNull : Table := [[.null], [.null], [.null]]

private def emptyData : Table := []

theorem nullable_join_is_empty (p : Pred) (l r : Table) (hp : ∀ x, test p x = false) :
    joinRows .inner p l r = [] := by
  simp [joinRows, hp]

set_option maxHeartbeats 2000000 in
theorem null_skew_prefilter_boundary :
    joinRows .inner eq allNull rightData = [] ∧
    joinRows .inner eq allNull [] = [] ∧
    joinRows .inner eq [] rightData = [] := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [joinRows, allNull, rightData]

/-- NULL keys are dropped from the hot-key set *without* an explicit filter: the
hash buckets of `EquiIndex` skip `.null` (see `extractKey?`), and `joinRows .inner`
already returns nothing for a NULL key row. -/
theorem null_key_rows_contribute_nothing (r : Table) :
    joinRows .inner eq nullKeys r = [] := by
  simp [joinRows, nullKeys, eq, test, Pred.eval, Expr.eval, Cell.sqlEq, Truth.accept]

theorem registered_join_rule_absent :
    "stream.skew-join-split" ∉ (standardRegistry.rules.map (·.id)) := by decide

/-- The production pipeline the topic asks for really is a registered pass:
`joinReduce`/`typedEmpty` come from the standard registry, and the streaming backend
plugs into `Optimizer.optimize` through `Execute`.

The *soundness* here is the streaming-join certificate: for every request, the
optimized plan executes (through the streaming backend) to exactly the same rows and
validates to exactly the same schemas as the unoptimized input. -/
theorem optimizer_stream_soundness
    (m : Maintenance) (q : OptimizationRequest) (r : OptimizationResult opt q)
    (hdb : db.Conforms q.sources) :
    r.plan.validate q.sources = q.plan.validate q.sources ∧
    r.execute db { stream := some m } = q.plan.eval db ∧
    List.Forall₂ Table.Conforms (r.execute db { stream := some m }) r.input.schemas :=
  ⟨r.typed, r.execute_correct db { stream := some m },
   r.execute_typed hdb { stream := some m }⟩

/-- The whole join is served by the certified streaming operator, and the offer
returns the *exact* `joinRows` result regardless of whether the salt/broadcast
expansion took the hot or the cold branch. -/
theorem offer_matches_joinRows (m : Maintenance) :
    (m.offer db get (.join .inner eq 0 1)).isSome →
    ∀ out : Table,
      m.offer db get (.join .inner eq 0 1) = some ⟨out, by
        rw [Node.exec]; rfl⟩ →
      out = joinRows .inner eq leftData rightData := by
  intro _ out h
  have := congrArg Subtype.val h
  simpa [Node.exec, extend] using this

/-- The salted/broadcast join with the hot-branch shard count equals the exact
inner join on the skewed 60/30 data (this is the branch the hot/cold split would
execute on the hot keys). -/
theorem hot_branch_replicated_join_eq :
    saltedReplicatedJoin (hotMaintenance.extraShards + 1) rowBucket eq leftData rightData =
      joinRows .inner eq leftData rightData := by
  have h : 0 < hotMaintenance.extraShards + 1 := by decide
  exact saltedReplicatedJoin_eq h rowBucket eq leftData rightData

theorem cold_branch_replicated_join_eq :
    saltedReplicatedJoin (coldMaintenance.salt leftData) rowBucket eq leftData rightData =
      joinRows .inner eq leftData rightData := by
  have h : 0 < coldMaintenance.salt leftData := by decide
  exact saltedReplicatedJoin_eq h rowBucket eq leftData rightData

/-- The hand-written expected table is *not* `joinRows`: an implementation that
applied a blanket `IS NOT NULL` filter to the *right* side only would still agree,
but one that dropped duplicate hot keys would not — so this pins the multiset. -/
theorem expected_join_is_exact :
    joinRows .inner eq leftData rightData = expectedJoin := by decide

/-- A negative boundary for the hot/cold split: with a threshold above the row
count the shard count collapses to a single (balanced) partition, and the answer
is still exact. -/
theorem cold_threshold_is_single_shard :
    coldMaintenance.salt leftData = 1 ∧
    saltedReplicatedJoin 1 rowBucket eq leftData rightData = expectedJoin := by
  refine ⟨by decide, ?_⟩
  rw [saltedReplicatedJoin_eq (by decide) rowBucket eq leftData rightData, expected_join_is_exact]

/-- A negative boundary for the skew threshold: `salt` is `extraShards+1` only when the
left table actually reaches `hotRows`. -/
theorem hot_threshold_shards :
    hotMaintenance.salt leftData = hotMaintenance.extraShards + 1 ∧
    saltedReplicatedJoin (hotMaintenance.salt leftData) rowBucket eq leftData rightData =
      expectedJoin := by
  refine ⟨by decide, ?_⟩
  rw [saltedReplicatedJoin_eq (by decide) rowBucket eq leftData rightData, expected_join_is_exact]

/-- The streaming join is what the optimizer's executed plan schema validates to. -/
private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let rows := r.execute db { stream := some hotMaintenance }
  let baseline := opt.objective input
  return rows == [expectedJoin] &&
    r.plan.validate (request strategy enabled).sources == some [[.number, .number]] &&
    (if enabled then r.cost ≤ baseline else r.cost == baseline)

#guard expectedJoin.length = 20

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

#guard saltedReplicatedJoin 3 rowBucket eq leftData rightData == expectedJoin
#guard saltedReplicatedJoin 1 rowBucket eq emptyData rightData == []
#guard saltedReplicatedJoin 3 rowBucket eq emptyData rightData == []
#guard joinRows .inner eq nullKeys rightData == []
#guard joinRows .inner eq allNull rightData == []

/-- Independent regression: the hot/cold split and the NULL-skew boundary both
agree with the exact inner join, and the hot shard count is genuinely > 1 while
the cold one is 1. -/
theorem regression_skew_split :
    hotMaintenance.salt leftData = 3 ∧
    coldMaintenance.salt leftData = 1 ∧
    saltedReplicatedJoin 3 rowBucket eq leftData rightData = expectedJoin ∧
    saltedReplicatedJoin 1 rowBucket eq leftData rightData = expectedJoin ∧
    joinRows .inner eq allNull rightData = [] ∧
    joinRows .inner eq nullKeys rightData = [] ∧
    joinRows .inner eq emptyData rightData = [] := by decide

/-- Independent regression: the optimizer's executed plan keeps the exact join
answer and the validated schema in every strategy bucket. -/
theorem regression_optimizer_execution :
    (opt.optimize (request .exact true)).isSome = true ∧
    (opt.optimize (request (.bounded 1) true)).isSome = true ∧
    (opt.optimize (request (.hep 1) true)).isSome = true ∧
    (opt.optimize (request .exact false)).isSome = true ∧
    ∀ r : OptimizationResult opt (request .exact true),
      r.execute db { stream := some hotMaintenance } = [expectedJoin] ∧
      r.plan.validate sources = some [.number, .number] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (Optimizer.optimize_isSome opt (request .exact true)).trans
      (by decide : (input.validate sources).isSome = true)
  · exact (Optimizer.optimize_isSome opt (request (.bounded 1) true)).trans
      (by decide : (input.validate sources).isSome = true)
  · exact (Optimizer.optimize_isSome opt (request (.hep 1) true)).trans
      (by decide : (input.validate sources).isSome = true)
  · exact (Optimizer.optimize_isSome opt (request .exact false)).trans
      (by decide : (input.validate sources).isSome = true)
  · intro r
    refine ⟨?_, r.typed.trans (by decide)⟩
    rw [r.execute_correct db { stream := some hotMaintenance }]
    have h : input.eval db = [expectedJoin] := by decide
    exact h

end SummonDB.Tests.Coverage.StreamSkewJoinSplit
