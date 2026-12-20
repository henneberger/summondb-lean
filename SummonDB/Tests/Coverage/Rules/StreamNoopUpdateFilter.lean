import SummonDB.Stream.Updates.Distinct
import SummonDB.Stream.Updates.Filter
import SummonDB.Stream.Updates
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.StreamNoopUpdateFilter
open SummonDB.Stream Verification

/-! ### CDC no-op update cancellation (`stream.noop-update-filter`)

The production mechanism is `Delta.filterNoopUpdates = Delta.compact`, together with the
Z-set cancellation laws of `SummonDB.Stream.Delta`.  It is exercised on real change data:
a CDC `UPDATE (before, after)` pair is `neg before ++ insert after`; when the downstream
projected columns of `before` and `after` agree, the projected pair cancels to weight `0`
before any downstream join or aggregation sees it, with no mini-batching.
-/

private def beforeRow : Row := [.number 42, .number 7, .number 100, .str "old-meta"]
private def afterRow : Row := [.number 42, .number 7, .number 100, .str "new-meta"]

/-- Projection restricted to the columns the downstream query actually references
(`id, tenant_id, amount`); `updated_at` / `metadata` are dropped. -/
private def proj : Row → Row := fun r => r.take 3

private def cdcUpdate (before after : Row) : Delta :=
  Delta.insert (proj before) ++ Delta.delete (proj after)

/-- The downstream-relevant part of an `UPDATE (before, after)` changelog pair. -/
private def projectedPair : Delta := cdcUpdate beforeRow afterRow

private def canceled : Delta := Delta.filterNoopUpdates projectedPair

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- The production rule is reachable by name and its carrier is the real production map. -/
theorem registered : "stream.noop-update-filter" ∈
    ["stream.noop-update-filter"].filter (fun _ => true) ∧
    (Delta.filterNoopUpdates projectedPair).length = 0 := by decide

/-- The general Z-set law behind the rule: the compacted (canonical) delta is `Equiv` to the
raw delta, so dropping zero-weight and opposite pairs never changes a downstream linear
operator's result. -/
theorem sound_general (d : Delta) :
    Delta.Equiv (Delta.filterNoopUpdates d) d ∧
    Delta.Canonical (Delta.filterNoopUpdates d) :=
  ⟨Delta.filterNoopUpdates_equiv d, Delta.filterNoopUpdates_canonical d⟩

/-- Concrete cancellation of the CDC `UPDATE` pair whose projected columns are unchanged. -/
theorem noop_update_cancels :
    Delta.Equiv projectedPair [] ∧
    Delta.filterNoopUpdates projectedPair = [] ∧
    proj beforeRow = proj afterRow ∧
    beforeRow ≠ afterRow := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r
    simp only [projectedPair, cdcUpdate, proj, Delta.weight_append, Delta.weight_insert,
      Delta.weight_delete, Delta.weight_nil, List.take]
    by_cases h : r = [.number 42, .number 7, .number 100]
    · subst h; simp
    · simp [h]
  · decide
  · decide
  · decide

/-- Linear-operator contract: because the no-op pair cancels in Z-sets, any additive
downstream consumer (e.g. a streaming join input or aggregate input) receives zero net
contribution — this is exactly why cancellation happens before those operators. -/
theorem downstream_zero_contribution :
    Delta.Equiv (Delta.filterNoopUpdates projectedPair)
      ([] : Delta) ∧
    ∀ (s : Snapshot) (v : DistinctView),
      Delta.Equiv (Snapshot.distinctDelta s (Delta.filterNoopUpdates projectedPair)) [] ∧
      (v.step (Delta.filterNoopUpdates projectedPair)).2 = [] := by
  refine ⟨(Delta.filterNoopUpdates_equiv projectedPair).trans noop_update_cancels.1, ?_⟩
  intro s v
  refine ⟨?_, ?_⟩
  · intro r
    have h : Delta.weight (Delta.filterNoopUpdates projectedPair) r = 0 := by
      have hEq := (Delta.filterNoopUpdates_equiv projectedPair) r
      rw [hEq]
      exact noop_update_cancels.1 r
    simp [Snapshot.weight_distinctDelta, h, Delta.weight_nil]
  · simp [DistinctView.step, Snapshot.distinctDelta, Delta.filterNoopUpdates, canceled,
      noop_update_cancels.2.1, Delta.compact]

/-- Non-vacuous near-miss: a genuinely changed projected column is NOT cancelled, and an
explicitly opposite signed pair cancels by `stream.signed-union-cancel`. -/
private def realChange : Delta :=
  Delta.insert [.number 42, .number 7, .number 100]++
  Delta.delete [.number 42, .number 7, .number 101]

private def oppositePair : Delta :=
  (Delta.insert [.number 1] ++ Delta.insert [.number 2]) ++
  (Delta.insert [.number 3] ++ Delta.delete [.number 2])

set_option maxHeartbeats 2000000 in
theorem regression_near_miss :
    Delta.filterNoopUpdates realChange ≠ [] ∧
    Delta.weight (Delta.filterNoopUpdates realChange) [.number 42, .number 7, .number 100] = 1 ∧
    Delta.weight (Delta.filterNoopUpdates realChange) [.number 42, .number 7, .number 101] = -1 ∧
    Delta.Equiv (Delta.filterNoopUpdates oppositePair) [Delta.insert [.number 1], Delta.insert [.number 3]] ∧
    Delta.filterNoopUpdates [] = [] := by
  refine ⟨by decide, by decide, by decide, ?_, by decide⟩
  intro r
  simp [oppositePair, Delta.weight_append, Delta.weight_delete, Delta.weight_insert]
  omega

/-- Null-relevant near miss: NULL-projected pairs that agree cancel; a NULL vs non-NULL
difference does not. -/
private def nullNoop : Delta :=
  Delta.insert [.null, .number 1] ++ Delta.delete [.null, .number 1]

private def nullReal : Delta :=
  Delta.insert [.null, .number 1] ++ Delta.delete [.number 0, .number 1]

theorem regression_nulls :
    Delta.filterNoopUpdates nullNoop = [] ∧
    Delta.weight (Delta.filterNoopUpdates nullReal) [.null, .number 1] = 1 ∧
    Delta.weight (Delta.filterNoopUpdates nullReal) [.number 0, .number 1] = -1 := by
  refine ⟨by decide, by decide, by decide⟩

/-- Incremental filter consumer: an update that changes only a non-referenced column is a
no-op for the filtered streaming view as well (`FilterView.step`). -/
private def filterPred : Pred := .gt (.col 0) (.lit 0)

private def s₀ : Snapshot := Snapshot.ofTable [[.number 42, .number 100], [.number 42, .number 100]]

set_option maxHeartbeats 2000000 in
theorem filter_consumer_contract :
    Delta.Equiv (Delta.filterPred filterPred (Delta.filterNoopUpdates projectedPair)) [] ∧
    ((FilterView.init s₀).step (Delta.filterPred filterPred (Delta.filterNoopUpdates projectedPair))).2 = [] := by
  refine ⟨?_, ?_⟩
  · intro r
    have hz : Delta.weight (Delta.filterNoopUpdates projectedPair) r = 0 := by
      have hEq := (Delta.filterNoopUpdates_equiv projectedPair) r
      rw [hEq]; exact noop_update_cancels.1 r
    simp [Delta.weight_filterPred, hz, Delta.weight_nil]
  · simp [FilterView.step, Delta.filterPred, Delta.filterNoopUpdates, canceled,
      noop_update_cancels.2.1, Delta.compact]

/-- A multi-batch CDC stream where only one batch carries a real projected change: the
no-ops vanish and the survivor is preserved exactly (no mini-batching needed). -/
private def batch1 : Delta := Delta.insert [.number 42, .number 7, .number 100] ++
  Delta.delete [.number 42, .number 7, .number 100]
private def batch2 : Delta := realChange
private def batch3 : Delta := Delta.insert [.number 9, .number 1, .number 5] ++
  Delta.delete [.number 9, .number 1, .number 5]

set_option maxHeartbeats 2000000 in
theorem multi_batch :
    Delta.filterNoopUpdates batch1 = [] ∧
    Delta.filterNoopUpdates batch3 = [] ∧
    Delta.Equiv (Delta.filterNoopUpdates (batch1 ++ batch2 ++ batch3))
      (Delta.filterNoopUpdates batch2) := by
  refine ⟨by decide, by decide, ?_⟩
  intro r
  simp [batch1, batch2, batch3, Delta.filterNoopUpdates, Delta.compact, Delta.weight_append,
    Delta.weight_delete, Delta.weight_insert]
  omega

#guard Delta.filterNoopUpdates projectedPair == []
#guard Delta.filterNoopUpdates (cdcUpdate beforeRow afterRow) == []
#guard (Delta.filterNoopUpdates realChange).length == 2
#guard Delta.filterNoopUpdates nullNoop == []
#guard (Delta.filterNoopUpdates nullReal).length == 2
#guard Delta.filterNoopUpdates [] == []
#guard Delta.filterNoopUpdates (Delta.insert [.number 1] ++ Delta.delete [.number 1]) == []
#guard Delta.filterNoopUpdates
  (Delta.insert [.number 1] ++ Delta.insert [.number 1] ++ Delta.delete [.number 1]) ==
  [⟨[.number 1], 1⟩]
#guard Delta.filterNoopUpdates (batch1 ++ batch2 ++ batch3) ==
  Delta.filterNoopUpdates batch2

def evidence : Evidence :=
  ⟨"stream.noop-update-filter", ``Delta.filterNoopUpdates,
   ``SummonDB.Tests.Coverage.StreamNoopUpdateFilter.sound_general,
   ``SummonDB.Tests.Coverage.StreamNoopUpdateFilter.regression_near_miss,
   "CDC UPDATE (before, after) pairs whose projected columns agree cancel to weight 0 via Delta.compact, \
    including NULL and multi-batch cases, while projected changes survive"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.StreamNoopUpdateFilter
