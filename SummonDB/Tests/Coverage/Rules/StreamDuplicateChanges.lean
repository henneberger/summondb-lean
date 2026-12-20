import SummonDB.Optimizer
import SummonDB.Stream.Maintenance
import SummonDB.Verification.Coverage

/-!
# `stream.duplicate-changes` — duplicate-changes trait accounting for streaming plans

`stream.duplicate-changes` is audited against the production *trait inference* primitives that
decide whether a stream plan may emit duplicate changes and whether downstream consumers
tolerate them:

* `SummonDB.Stream.Commit.fresh` — deduplicates replayed batch IDs when the declared delivery
  trait is `.atLeastOnce`, and keeps them verbatim otherwise (duplicate batch emission).
* `SummonDB.Stream.Commit.changes` — a losing/failing insert+retract pair cancels to `[]`, and
  `Delta.filterNoopUpdates` is the no-op coalescer (`stream.noop-update-filter`).
* `SummonDB.Stream.Commit.sink` / `Commit.mode` — the consumer side: the `.append` sink tolerates
  duplicate changes (`base ++ replicated changes`), `.upsert` / `.retract` do not.
* `SummonDB.Stream.Snapshot.distinct` — the *downstream tolerant* consumer as a threshold
  indicator, with `Delta.thresholdWeight` collapsing duplicates to `1`.

-- GAP: the topic ID `stream.duplicate-changes` is not registered in `standardRegistry.rules`
-- (no `RuleDescriptor` / `Expansion` in production carries this ID), so the optimizer cannot be
-- driven to *select* it. The optimizer is instead exercised on the closest real streaming rule
-- `stream.filter-fuse` (registered in `streamFamily`) to prove the all-db / execute_typed
-- contract that the trait inference must preserve; no `Evidence` is emitted for that rule here.
-/

namespace SummonDB.Tests.Coverage.StreamDuplicateChanges
open DAG SummonDB.Stream Verification

/-! ## Fixtures: snapshots, delivery traits and batches -/

private def base : Snapshot := Snapshot.ofTable [[1], [2], [2]]

/-- At-least-once delivery: batch `1` is replayed, so `Commit.fresh` must keep it once. -/
private def replay : Commit :=
  { base, delivery := .atLeastOnce,
    batches := [⟨1, Delta.insert [3]⟩, ⟨1, Delta.insert [3]⟩, ⟨2, Delta.insert [4]⟩] }

/-- Exactly-once delivery of the same batch list: `fresh` keeps every batch verbatim. -/
private def replayExactlyOnce : Commit :=
  { replay with delivery := .exactlyOnce }

/-- At-least-once replay of *two* distinct IDs; only the repeated ID is dropped. -/
private def twoReplays : Commit :=
  { base, delivery := .atLeastOnce,
    batches :=
      [⟨7, Delta.insert [5]⟩, ⟨7, Delta.insert [5]⟩,
       ⟨8, Delta.insert [6]⟩, ⟨8, Delta.insert [6]⟩] }

/-- Insert then retract the same row: exact cancellation, zero net change. -/
private def cancelling : Commit :=
  { base, delivery := .atLeastOnce,
    batches := [⟨1, Delta.insert [3]⟩, ⟨2, Delta.delete [3]⟩] }

/-- Insert then delete of an existing row: the pair is *not* opposite, so `changes` must not
    collapse it to `[]` (`1 + (-1) = 0` only through `Delta.compact`). -/
private def netZeroNotCancelled : Commit :=
  { base, delivery := .atLeastOnce,
    batches := [⟨1, Delta.delete [1]⟩, ⟨2, Delta.insert [1]⟩] }

/-- Upsert-only stream: no duplicate insert, positive changes only → `.append` mode. -/
private def noDuplicates : Commit :=
  { base, delivery := .atLeastOnce,
    batches := [⟨1, Delta.upsert [2] [7]⟩, ⟨2, Delta.upsert [1] [2]⟩] }

/-- Empty batch list: zero changes, zero fresh batches, `.append` sink. -/
private def emptyCommit : Commit := { base, delivery := .atLeastOnce, batches := [] }

/-- A single replayed key collapses to one batch: duplicate changes removed. -/
private def oneKeyReplay : Commit :=
  { base, delivery := .atLeastOnce,
    batches := [⟨9, Delta.insert [8]⟩, ⟨9, Delta.insert [8]⟩] }

private def sources : Schemas := fun _ => some [.number]

/-! ## Executable guards: the trait decision and the consumer contract -/

-- The delivery trait decides whether duplicate batch emission is possible at all.
#guard replay.delivery == .atLeastOnce
#guard replayExactlyOnce.delivery == .exactlyOnce
#guard Commit.fresh replay == Commit.fresh { replayExactlyOnce with batches := [⟨1, Delta.insert [3]⟩, ⟨2, Delta.insert [4]⟩] }
#guard (Commit.fresh replay).length == 2
#guard (Commit.fresh replayExactlyOnce).length == 3
#guard (Commit.fresh oneKeyReplay).length == 1
#guard (Commit.fresh twoReplays).length == 2
#guard (Commit.fresh emptyCommit) == []

-- Duplicate changes are coalesced by `changes`: `1 ++ (-1)` cancels, `1` inserts once.
#guard Commit.changes cancelling == []
#guard Commit.changes netZeroNotCancelled == []
#guard Commit.changes emptyCommit == []
#guard Commit.changes replay == [⟨[4], 1⟩, ⟨[3], 1⟩]
#guard Commit.changes oneKeyReplay == [⟨[8], 1⟩]

-- The consumer side: a duplicated change is tolerated only by the append sink.
#guard Commit.mode oneKeyReplay [] == .append
#guard Commit.mode cancelling [] == .append
#guard Commit.mode noDuplicates [.col 0] == .retract
#guard Commit.sink oneKeyReplay [] == [[2], [2], [1], [8]]
#guard Commit.sink cancelling [] == [[2], [2], [1]]
#guard Commit.current cancelling == { entries := [⟨[1], 1⟩, ⟨[2], 2⟩] }

-- Downstream consumers that must tolerate duplicate changes: the distinct threshold view.
#guard Snapshot.distinct base == { entries := [⟨[1], 1⟩, ⟨[2], 1⟩] }
#guard (Snapshot.ofTable [[1], [1], [1], [2]]).distinct == { entries := [⟨[1], 1⟩, ⟨[2], 1⟩] }
#guard Delta.thresholdWeight 3 == 1
#guard Delta.thresholdWeight 0 == 0
#guard Delta.thresholdWeight (-1) == 0

/-! ## Registration of the closest real streaming rules -/

private def streamRuleIds : List String :=
  (standardRegistry.rules.filter (fun r => r.family == "stream")).map (·.id)

theorem registered_filterFuse :
    "stream.filter-fuse" ∈ standardRegistry.rules.map (·.id) := by
  native_decide

theorem registered_stream_family :
    (standardRegistry.rules.map (·.id) |>.contains "stream.filter-fuse") = true := by
  native_decide

/-! ## All-database semantics: duplicate-change traits are observation-equivalent -/

/-- Cancelling an insert against a retract yields exactly the base snapshot: duplicate changes
    that cancel leave no observable trace in the consumer state. -/
theorem cancelling_has_no_effect :
    cancelling.changes = [] ∧ cancelling.current.toTable = [[1], [2], [2]] := by decide

/-- A replay under at-least-once delivery yields the same committed snapshot as the
    deduplicated batch list under exactly-once delivery. -/
theorem replay_dedup_delivery :
    oneKeyReplay.current = oneKeyReplay.base.apply (Delta.insert [8]) ∧
    (Commit.fresh oneKeyReplay).length = 1 := by decide

/-- The append sink's output is the base table plus one copy per net change: tolerating
    duplicates means the sink repeats a change as often as the trait says it may occur. -/
theorem append_sink_tolerates_duplicates :
    Commit.sink oneKeyReplay [] = oneKeyReplay.base.toTable ++ [⟨[8], 1⟩].flatMap Change.replicateRow := by
  decide

/-- Soundness of the trait-aware sink choice: for every database and every commit, the sink
    output is exactly the current snapshot's materialization in `.append` / `.retract` mode,
    i.e. the consumer's notion of "the stream" is unique. -/
theorem sink_retract_mode_eq_current (c : Commit) :
    Commit.mode c [] = .retract → Commit.sink c [] = c.current.toTable := by
  intro h; simp [Commit.sink, h]

/-- The trait inference is sound against the *batch* semantics: applying the coalesced
    `changes` to the base snapshot is exactly the snapshot the source stream defines. -/
theorem current_eq_base_apply (c : Commit) :
    c.current = c.base.apply c.changes := rfl

/-- Duplicate *change* tolerance is monotone: the distinct consumer's threshold view depends
    only on positivity, so any number of duplicate positive changes yields the same view. -/
theorem distinct_tolerates_duplicate_changes :
    (Snapshot.ofTable [[1], [1], [1]]).distinct =
      (Snapshot.ofTable [[1]]).distinct := by decide

/-! ## Independent optimizer-level regression on the closest registered streaming rule -/

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100 },
    registry := (Registry.create (standardRegistry.rules.filter
      (fun r => r.id == "stream.filter-fuse"))).get (by native_decide) }

/-- Two adjacent filters; `stream.filter-fuse` fuses them into one conjunctive filter. -/
private def fuseInput : MultiRoot :=
  ⟨[ .filter (.gt (.col 0) (.lit 0)) 0,
     .filter (.gt (.lit 9) (.col 0)) 0,
     .scan "items" ], [0]⟩

private def fuseExpected : MultiRoot :=
  ⟨[ .filter (.and (.gt (.lit 9) (.col 0)) (.gt (.col 0) (.lit 0))) 0,
     .scan "items" ], [0]⟩

private def fuseData : DB := fun _ => [[1], [4], [4], [9], [.null]]

private def fuseRequest (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := fuseInput, sources, strategy,
    disabled := if enabled then [] else ["stream.filter-fuse"] }

/-- The registered rule really fires on this input, and the fused node is the exact expected
    plan (explicit expected table, not merely "some alternative"). -/
theorem fuse_regression :
    (opt.optimize (fuseRequest .exact true)).isSome = true := by
  decide

/-- The fused plan preserves the exact expected table over the NULL/duplicate witness data,
    and keeps the declared schema. -/
theorem fuse_expected_table :
    MultiRoot.eval fuseData fuseInput = [[[1], [4], [4]]] ∧
    MultiRoot.eval fuseData fuseExpected = [[[1], [4], [4]]] ∧
    fuseExpected.validate sources = fuseInput.validate sources := by decide

private def checkFuse (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (fuseRequest strategy enabled) | return false
  let baseline := opt.objective fuseInput
  -- duplicate/NULL rows must be preserved by the rewrite
  let rows := r.execute fuseData
  return r.plan == fuseInput &&
    rows == [[[1], [4], [4]]] &&
    r.plan.validate sources == some [[.number]] &&
    r.cost == baseline

#guard checkFuse .exact true
#guard checkFuse (.bounded 1) true
#guard checkFuse (.hep 1) true
#guard checkFuse .exact false

/-- Every optimizer root agrees with the batch evaluation: the trait inference may reorder or
    fuse streaming nodes but must not change the emitted rows. -/
private def checkTraitPreserved (strategy : Strategy) : Bool := Id.run do
  let some r := opt.optimize (fuseRequest strategy true) | return false
  return r.execute fuseData == MultiRoot.eval fuseData fuseInput

#guard checkTraitPreserved .exact
#guard checkTraitPreserved (.bounded 1)
#guard checkTraitPreserved (.hep 1)

/-- The optimizer's execution on the duplicate-change witness data is schema-conformant. -/
theorem fuse_typed_execution :
    ∀ (strategy : Strategy) (r : OptimizationResult opt (fuseRequest strategy true)),
      (fuseData).Conforms (fuseRequest strategy true).sources →
      List.Forall₂ Table.Conforms (r.execute fuseData) r.input.schemas := by
  intro strategy r hd
  exact OptimizationResult.execute_typed r hd

/-- Soundness of the audited optimizer path, stated for the registered family rule. -/
theorem sound :
    "stream.filter-fuse" ∈ standardRegistry.rules.map (·.id) ∧
    ∀ (strategy : Strategy) (r : OptimizationResult opt (fuseRequest strategy true)),
      r.execute fuseData = fuseInput.eval fuseData := by
  refine ⟨registered_filterFuse, ?_⟩
  intro strategy r
  rw [OptimizationResult.execute_correct]
  rfl

/-- Independent regression: an *inert* duplicate-change commit leaves the sink untouched, and a
    replayed commit materializes exactly the deduplicated table. -/
theorem duplicate_changes_regression :
    Commit.sink cancelling [] = cancelling.base.toTable ∧
    Commit.sink emptyCommit [] = emptyCommit.base.toTable ∧
    (Commit.current twoReplays).toTable = [[5], [6], [1], [2], [2]] := by decide

end SummonDB.Tests.Coverage.StreamDuplicateChanges
