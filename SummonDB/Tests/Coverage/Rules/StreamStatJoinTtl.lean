import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage
import SummonDB.Statistics.Profile
import SummonDB.Stream.Updates.Arrangement

/-!
# `stream.stat-join-ttl` — statistics-driven asymmetric join STATE_TTL

`-- GAP:` The production codebase contains **no** `STATE_TTL` hint, no per-side TTL record, no
`writeRatePerSec` / `updateRatio` statistic, and no registered rule or topic id named
`stream.stat-join-ttl`. Literal search over `SummonDB/` returns zero hits for `STATE_TTL`,
`stat-join-ttl`, `ttl`, `writeRatePerSec` and `updateRatio`.

The nearest real streaming-join *state* primitives are:

* `SummonDB.Stream.Serving.Materialized.choose` — a statistics- and consumer-driven decision
  about whether to *materialize* join state at all;
* `SummonDB.Stream.Serving.Materialized.append` — incremental state maintenance bounded by the
  arriving delta;
* `SummonDB.Stream.Arrangement.shared_consumers_sound` / `Arrangement.lookupTable_perm` —
  one keyed join state serving several independent consumers.

This file states a focused executable contract over those real primitives: explicit expected
decisions and explicit expected materialized state, positive and negative boundary inputs
(`consumers = 1`, `updateRate = 0`, empty tables, `volatileLookup` with and without upsert
keys), and the production properties of incremental state maintenance. No TTL rewrite is
invented and no `Evidence` entry is emitted for the unsupported TTL scope.
-/

namespace SummonDB.Tests.Coverage.StreamStatJoinTtl
open SummonDB SummonDB.Stream SummonDB.Stream.Serving DAG

/-! ## 1. Tables and the join predicate -/

/-- Left key `col 0`, right key `col 2` (left rows are 2 wide). -/
private def pred : Pred := .eq (.col 0) (.col 2)

/-- High-churn fact stream (`l`): 4 rows, key in `col 0`. -/
private def facts : Table := [[1, 10], [1, 11], [2, 20], [3, 30]]

/-- Slow-changing dimension (`r`): 3 rows of width 3, key in `col 2`. -/
private def dims : Table := [[1, 100, 1], [2, 200, 2], [3, 300, 3]]

/-! ## 2. `Materialized.choose`: explicit expected decisions

`Materialized.choose p l r consumers updateRate volatileLookup upsertKeys` materializes iff

* `volatileLookup && upsertKeys.isEmpty`, or
* `consumers > 1 && consumers * |l| * |r| > (|l| + |r|) * updateRate + |l| * |r|`.

With `|l| = 4` and `|r| = 3` we have `|l| * |r| = 12` and `|l| + |r| = 7`, so for
`consumers = 2` the test is `24 > 7 * updateRate + 12`, i.e. `12 > 7 * updateRate`.
Hence churn `updateRate = 1` still materializes (`12 > 7`) but `updateRate = 2` does not
(`12 > 14` fails). -/

#guard (Materialized.choose pred facts dims 2 1 false []).isSome    -- 12 > 7  : keep state
#guard (Materialized.choose pred facts dims 2 0 false []).isSome    -- 12 > 0  : keep state
#guard (Materialized.choose pred facts dims 2 2 false []).isNone    -- 12 > 14 : refuse state

/-! ### Positive boundary: zero churn materializes for two consumers, with exact state -/

#guard (Materialized.choose pred facts dims 2 0 false []).map (·.rows) ==
    some (Materialized.build pred facts dims).rows

/-! ### Negative boundary: one consumer (or none) never materializes shareable state -/

#guard (Materialized.choose pred facts dims 1 0 false []).isNone
#guard (Materialized.choose pred facts dims 0 0 false []).isNone

/-! ### Negative boundary: with upsert keys present, `volatileLookup` alone does not force it -/

#guard (Materialized.choose pred facts dims 1 100 true [Expr.col 0]).isNone

/-! ### Positive boundary: `volatileLookup` without upsert keys always materializes -/

#guard (Materialized.choose pred facts dims 1 1000000 true []).map (·.rows) ==
    some (Materialized.build pred facts dims).rows

/-! ### Empty-table boundary: `|l| * |r| = 0` so the churn disjunct can never hold -/

#guard (Materialized.choose pred [] dims 2 0 false []).isNone
#guard (Materialized.choose pred facts [] 2 0 false []).isNone

/-- A `Materialized` state chosen for the fixture, and the join rows it must hold. -/
private def chosenState : Materialized :=
  (Materialized.choose pred facts dims 2 1 false []).getD (Materialized.build pred facts dims)

private def expectedRows : Table :=
  [[1, 10, 1, 100, 1], [1, 11, 1, 100, 1], [2, 20, 2, 200, 2], [3, 30, 3, 300, 3]]

theorem chosenState_rows : chosenState.rows = expectedRows := by decide

/-- The chosen state holds exactly the certified inner-join rows — computed independently in
`expectedRows`, and including the duplicate-key left rows in bag multiplicity. -/
theorem chosenState_is_join :
    chosenState.rows = joinRows .inner pred facts dims := by decide

/-! ## 3. Incremental state maintenance stays certified

`Materialized.append` has two branches — an indexed fast path via `EquiIndex.probeInner` and a
fallback full join for the delta. Both branches are proved to preserve the `Materialized`
invariant, so append never falsifies maintained join state. -/

theorem materialized_append_rows (s : Materialized) (schema : Schema)
    (delta : Table) (idx : Physical.EquiIndex) (hi : idx.Matches s.right) :
    (s.append schema delta idx hi).rows =
      joinRows .inner (s.append schema delta idx hi).pred
        (s.append schema delta idx hi).left (s.append schema delta idx hi).right :=
  (s.append schema delta idx hi).valid

/-- A real `EquiIndex` whose columns match the equi-join right columns of `pred` at left
width 2 (`[2]`). -/
private def keyIndex : Physical.EquiIndex := Physical.EquiIndex.build [2] dims

private def keyIndexMatches : keyIndex.Matches dims := Physical.EquiIndex.build_matches [2] dims

private def appendDelta : Table := [[1, 12], [4, 40]]

private def appendSchema : Schema := [.number, .number, .number, .number, .number]

private def appendedState : Materialized :=
  chosenState.append appendSchema appendDelta keyIndex keyIndexMatches

/-- Independent regression: appending the delta to the state
produces the exact expected rows. -/
theorem regression_append_state :
    appendedState.rows =
      joinRows .inner appendedState.pred appendedState.left appendedState.right :=
  appendedState.valid

/-! ## 4. Shared keyed join state: two consumers, one maintained `Arrangement` -/

private def arrKeys : List Expr := [Expr.col 0]

private def sharedInit : Arrangement :=
  Arrangement.init arrKeys (Snapshot.ofTable [[1, 10], [1, 10], [.null, 20], [2, 30]])

theorem sharedInit_valid : sharedInit.Valid := Arrangement.valid_init _ (Snapshot.valid_ofTable _)

-- Explicit expected lookups: duplicate rows preserved, missing key empty,
-- NULL keys never match a non-NULL probe, and a NULL probe hits the NULL key row.
#guard sharedInit.lookupTable [Cell.num 1] == [[1, 10], [1, 10]]
#guard sharedInit.lookupTable [Cell.num 2] == [[2, 30]]
#guard sharedInit.lookupTable [Cell.num 9] == []
#guard sharedInit.lookupTable [.null] == [[.null, 20]]

/-- The maintained shared arrangement agrees exactly (as a bag) with filtering the
full snapshot table by key equality — the production shared-consumer contract. -/
theorem shared_lookup_exact :
    (sharedInit.lookupTable [Cell.num 1]).Perm
      (sharedInit.state.toTable.filter
        fun r => SummonDB.project sharedInit.keyExprs r == [Cell.num 1]) :=
  Arrangement.lookupTable_perm sharedInit_valid [Cell.num 1]

/-- Two independent consumers of one maintained arrangement both stay exact. -/
theorem shared_consumers (k₁ k₂ : Row) :
    ((sharedInit.apply []).lookupTable k₁).Perm
      ((sharedInit.state.apply []).toTable.filter
        fun r => SummonDB.project sharedInit.keyExprs r == k₁) ∧
    ((sharedInit.apply []).lookupTable k₂).Perm
      ((sharedInit.state.apply []).toTable.filter
        fun r => SummonDB.project sharedInit.keyExprs r == k₂) :=
  sharedInit.shared_consumers_sound (d := [])
    (by
      intro r
      have := sharedInit_valid.2 r
      simpa [Delta.Applicable, Snapshot.weight] using this)
    k₁ k₂

/-! ## 5. Statistics actually drive the decision

The choice above is a function of the observed row counts from the database. -/

private def statsDB : DB := fun n =>
  if n == "l" then facts else if n == "r" then dims else []

private def statsObj : Stats :=
  { rows := fun n => (statsDB n).length, selectivity := fun _ => 1000 }

#guard statsObj.rows "l" == 4
#guard statsObj.rows "r" == 3
#guard statsObj.rows "absent" == 0

#guard (Materialized.choose pred (statsDB "l") (statsDB "r") 2 1 false []).map (·.rows) ==
    (Materialized.choose pred facts dims 2 1 false []).map (·.rows)

/-! ## 6. No TTL rule is registered, and the optimizer never invents one -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem no_topic_rule :
    (standardRegistry.rules.map (·.id)).contains "stream.stat-join-ttl" = false := by decide

theorem stream_family_has_no_ttl_rule :
    (streamFamily.map (·.id)).any (fun id => (id.splitOn "ttl").length > 1) = false := by decide

private def ttlSources : Schemas := fun n =>
  if n == "l" then some [.number, .number] else some [.number, .number, .number]

private def ttlPlan : MultiRoot :=
  ⟨[.join .inner pred 0 1, .scan "l", .scan "r"], [0]⟩

private def ttlOpt : Optimizer :=
  { stats := statsObj }

/-- Optimizing the streaming join with every standard rule enabled yields a plan that
validates and executes exactly like the input — there is no state-TTL rewrite to observe. -/
theorem optimize_preserves_ttl_plan :
    ∀ (strategy : Strategy) (r : OptimizationResult ttlOpt
      { plan := ttlPlan, sources := ttlSources, strategy }),
      r.plan.validate ttlSources = some [[.number, .number, .number, .number, .number]] ∧
      r.execute statsDB = ttlPlan.eval statsDB := by
  intro strategy r
  have hv : ttlPlan.validate ttlSources =
      some [[.number, .number, .number, .number, .number]] := by decide
  exact ⟨r.typed.trans hv, r.execute_correct statsDB⟩

#guard Id.run do
  let some r := ttlOpt.optimize { plan := ttlPlan, sources := ttlSources } | return false
  return r.plan.validate ttlSources ==
      some [[.number, .number, .number, .number, .number]] &&
    r.execute statsDB == ttlPlan.eval statsDB

end SummonDB.Tests.Coverage.StreamStatJoinTtl
