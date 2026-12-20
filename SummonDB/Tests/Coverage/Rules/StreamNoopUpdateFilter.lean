import SummonDB.Stream.Updates
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.StreamNoopUpdateFilter
open SummonDB.Stream Verification

/-! ### CDC no-op update cancellation (`stream.noop-update-filter`)

## Scope and production behaviour

The topic is implemented by the real production map

```
Delta.filterNoopUpdates (d : Delta) : Delta := Delta.compact d
```

in `SummonDB/Stream/Updates/Distinct.lean` (`Delta.compact`, which consolidates duplicate row
keys and drops zero weights, lives in `SummonDB/Stream/Updates/Delta.lean`).  It is **not** a
DAG rewrite: no entry with this id is registered in `standardRegistry.rules`, so the topic has
no optimizer-selectable rule and no `Evidence` entry can be audited against a production
registry rule.  What we prove here are the exact contracts of the real production primitives:

* `Delta.filterNoopUpdates_equiv` / `Delta.filterNoopUpdates_canonical` (Z-set cancellation),
* `Delta.compact_eq_nil_iff` (zero weight everywhere iff the consolidated delta is empty),
* `Snapshot.distinctDelta` (incremental distinct-map delta),
* `Delta.aggCount`, `Delta.aggNumCount`, `Delta.aggSum`, `Delta.aggCountExpr`
  (the linear aggregate weights maintained by `GroupAggView.step`),
* `FilterView.step` (incremental filter view).

A CDC `UPDATE (before, after)` change is modeled on the *projected* rows as the retraction of
the old row followed by the insertion of the new row:
`Delta.delete (project es before) ++ Delta.insert (project es after)`.  When the downstream
projected columns agree the two entries carry opposite weights, the delta has weight `0` on
every row and `Delta.filterNoopUpdates` returns `[]`, so no downstream streaming join or
aggregation sees a retraction.  Cancellation is per event, hence no mini-batching is needed.
-/

private def beforeRow : Row := [.num 42, .num 7, .num 100, .text "old-meta"]
private def afterRow : Row := [.num 42, .num 7, .num 100, .text "new-meta"]

/-- The downstream query references only the first three columns
(`id`, `tenant_id`, `amount`); `updated_at` / `metadata` are unreferenced. -/
private def queryCols : List Expr := [.col 0, .col 1, .col 2]

/-- Project a row onto the referenced columns using the production `SummonDB.project`. -/
private def projRow (r : Row) : Row := SummonDB.project queryCols r

/-- One CDC `UPDATE (before, after)` event on projected rows:
retract the old row, insert the new row. -/
private def cdcUpdate (b a : Row) : Delta :=
  Delta.delete (projRow b) ++ Delta.insert (projRow a)

/-- The event whose referenced columns are unchanged (`metadata` differs only). -/
private def projectedPair : Delta := cdcUpdate beforeRow afterRow

/-- The event whose referenced `amount` column really changes. -/
private def realChange : Delta :=
  Delta.delete [.num 42, .num 7, .num 100] ++
  Delta.insert [.num 42, .num 7, .num 101]

/-- `NULL` on the referenced columns: equal pairs cancel, a `NULL`/non-`NULL` change does not. -/
private def nullNoop : Delta :=
  Delta.delete [.null, .num 1] ++ Delta.insert [.null, .num 1]

private def nullReal : Delta :=
  Delta.delete [.null, .num 1] ++ Delta.insert [.num 0, .num 1]

/-- Duplicate keys: an insert/insert/delete triple consolidates to weight `1`. -/
private def dupPair : Delta :=
  Delta.insert [.num 1] ++ Delta.insert [.num 1] ++ Delta.delete [.num 1]

/-- A batch of events: a cancelled no-op, a real change and another cancelled no-op. -/
private def batch : Delta :=
  (cdcUpdate [.num 1, .num 2, .num 3] [.num 1, .num 2, .num 3, .text "x"]) ++ realChange ++
    (Delta.delete [.num 9] ++ Delta.insert [.num 9])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- Shape of the cancelled no-op event: the projected old and new rows agree while the raw
CDC rows differ, and `filterNoopUpdates` maps the pair to the empty delta. -/
theorem noop_shape :
    projRow beforeRow = projRow afterRow ∧
    beforeRow ≠ afterRow ∧
    Delta.filterNoopUpdates projectedPair = [] := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel

/-- The general Z-set law behind `stream.noop-update-filter`: consolidation is weight
preserving and canonical, so dropping zero-weight and opposite-weight entries never changes
the value of a downstream linear streaming operator. -/
theorem sound_general (d : Delta) :
    Delta.Equiv (Delta.filterNoopUpdates d) d ∧
    Delta.Canonical (Delta.filterNoopUpdates d) :=
  ⟨Delta.filterNoopUpdates_equiv d, Delta.filterNoopUpdates_canonical d⟩

/-- Cancellation of the no-op `UPDATE` pair: its Z-set weight is identically `0`, which via
`Delta.compact_eq_nil_iff` is exactly why `filterNoopUpdates` returns the empty delta. -/
theorem noop_update_cancels :
    Delta.Equiv projectedPair [] ∧
    (∀ r, Delta.weight projectedPair r = 0) ∧
    Delta.filterNoopUpdates projectedPair = [] ∧
    Delta.totalWeight projectedPair = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r
    simp only [projectedPair, cdcUpdate, Delta.weight_append, Delta.weight_delete,
      Delta.weight_insert, Delta.weight_nil]
    have heq : projRow afterRow = projRow beforeRow := noop_shape.1.symm
    rw [heq]
    by_cases h : projRow beforeRow = r
    · simp [h]
    · simp [h]
  · intro r
    simp only [projectedPair, cdcUpdate, Delta.weight_append, Delta.weight_delete,
      Delta.weight_insert, Delta.weight_nil]
    have heq : projRow afterRow = projRow beforeRow := noop_shape.1.symm
    rw [heq]
    by_cases h : projRow beforeRow = r
    · simp [h]
    · simp [h]
  · decide
  · decide

/-- Downstream contract on the real incremental distinct map: the delta a consumer receives
from the cancelled event is empty, so `Snapshot.distinctDelta` emits nothing and a
`DistinctView` stepped with it is literally the view stepped with `[]`, for every committed
snapshot. -/
theorem distinct_consumer_untouched (s : Snapshot) :
    Delta.filterNoopUpdates projectedPair = [] ∧
    Snapshot.distinctDelta s (Delta.filterNoopUpdates projectedPair) = [] ∧
    (Snapshot.distinctDelta s projectedPair).length = 0 ∧
    (DistinctView.init s).step (Delta.filterNoopUpdates projectedPair) =
      (DistinctView.init s).step [] := by
  have hnil : Delta.filterNoopUpdates projectedPair = [] := noop_update_cancels.2.2.1
  have hcomp : projectedPair.compact = [] := hnil
  refine ⟨hnil, ?_, ?_, ?_⟩
  · simp [hnil, Snapshot.distinctDelta, Delta.compact]
  · simp [Snapshot.distinctDelta, hcomp]
  · simp [DistinctView.step, hnil, Snapshot.distinctDelta, Delta.compact]

/-- Downstream contract on the real streaming aggregate weights: for every predicate `p` and
value expression `e` the linear aggregate carried by the cancelled event is `0`, exactly as
for the empty delta.  These are the weight functions that `GroupAggView.step` folds over a
delta. -/
theorem aggregate_consumer_zero (p : Pred) (e : Expr) :
    Delta.aggCount p (Delta.filterNoopUpdates projectedPair) = 0 ∧
    Delta.aggNumCount p e (Delta.filterNoopUpdates projectedPair) = 0 ∧
    Delta.aggSum p e (Delta.filterNoopUpdates projectedPair) = 0 ∧
    Delta.aggCountExpr p e (Delta.filterNoopUpdates projectedPair) = 0 := by
  have hnil : Delta.filterNoopUpdates projectedPair = [] := noop_update_cancels.2.2.1
  simp [hnil, Delta.aggCount, Delta.aggNumCount, Delta.aggSum, Delta.aggCountExpr]

/-- Per-event cancellation needs no mini-batching: stepping a `FilterView` through the
cancelled event is stepping it through the empty delta, and stepping through a batch that
contains the cancelled event equals stepping through the batch with that event removed. -/
theorem batchwise_agrees (p : Pred) (s : Snapshot) :
    (FilterView.init p s).step (Delta.filterNoopUpdates projectedPair) =
      (FilterView.init p s).step [] ∧
    (FilterView.init p s).step (Delta.filterNoopUpdates (projectedPair ++ realChange)) =
      (FilterView.init p s).step (Delta.filterNoopUpdates realChange) := by
  refine ⟨?_, ?_⟩
  · have hnil : Delta.filterNoopUpdates projectedPair = [] := noop_update_cancels.2.2.1
    simp [FilterView.step, hnil, Delta.filterPred]
  · have h : Delta.filterNoopUpdates (projectedPair ++ realChange) =
        Delta.filterNoopUpdates realChange := by decide +kernel
    rw [h]

/-- The consecutive `Delta.filterNoopUpdates` mechanism commutes with concatenation up to
Z-set equivalence, so a batch of CDC events may be consolidated once per event. -/
theorem filterNoopUpdates_append_equiv (d₁ d₂ : Delta) :
    Delta.Equiv (Delta.filterNoopUpdates (d₁ ++ d₂))
      (Delta.filterNoopUpdates (Delta.filterNoopUpdates d₁) ++
        Delta.filterNoopUpdates d₂) := by
  intro r
  simp only [Delta.filterNoopUpdates, Delta.weight_compact, Delta.weight_append]

/-- A real projected change survives; an explicit signed cancellation collapses; the empty
delta stays empty; a duplicate-key triple consolidates to a single weight-`1` entry. -/
theorem regression_near_miss :
    Delta.filterNoopUpdates realChange ≠ [] ∧
    Delta.weight (Delta.filterNoopUpdates realChange)
      [.num 42, .num 7, .num 100] = -1 ∧
    Delta.weight (Delta.filterNoopUpdates realChange)
      [.num 42, .num 7, .num 101] = 1 ∧
    Delta.filterNoopUpdates (Delta.insert [.num 1] ++ Delta.delete [.num 1]) = [] ∧
    Delta.filterNoopUpdates [] = [] ∧
    Delta.filterNoopUpdates dupPair = [⟨[.num 1], 1⟩] := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- `NULL`-relevant near miss: a pair agreeing on a `NULL` projected column cancels, while a
`NULL` versus non-`NULL` difference does not. -/
theorem regression_nulls :
    Delta.filterNoopUpdates nullNoop = [] ∧
    Delta.weight (Delta.filterNoopUpdates nullReal) [.null, .num 1] = -1 ∧
    Delta.weight (Delta.filterNoopUpdates nullReal) [.num 0, .num 1] = 1 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Batch-level exactness: the cancelled events inside `batch` disappear and the survivor is
the consolidation of `realChange` alone. -/
theorem batch_exact :
    Delta.filterNoopUpdates batch = Delta.filterNoopUpdates realChange := by
  decide +kernel

/-! ### Executable checks (positive and negative boundary inputs) -/

#guard Delta.filterNoopUpdates projectedPair == []
#guard Delta.filterNoopUpdates (cdcUpdate beforeRow afterRow) == []
#guard projRow beforeRow == projRow afterRow
#guard beforeRow != afterRow
#guard (Delta.filterNoopUpdates realChange).length == 2
#guard Delta.filterNoopUpdates nullNoop == []
#guard (Delta.filterNoopUpdates nullReal).length == 2
#guard Delta.filterNoopUpdates [] == []
#guard Delta.filterNoopUpdates (Delta.insert [.num 1] ++ Delta.delete [.num 1]) == []
#guard Delta.filterNoopUpdates dupPair == [⟨[.num 1], 1⟩]
#guard Delta.filterNoopUpdates batch == Delta.filterNoopUpdates realChange
#guard (Delta.filterNoopUpdates projectedPair).isEmpty == true
#guard (Snapshot.distinctDelta (Snapshot.ofTable [[.num 42, .num 7, .num 100]])
    (Delta.filterNoopUpdates projectedPair)).isEmpty == true
#guard Delta.aggCount (.gt (.col 2) (.lit 0))
    (Delta.filterNoopUpdates projectedPair) == 0

-- GAP: `stream.noop-update-filter` is a delta-level filter, not a DAG rewrite rule; nothing
-- with this id is registered in `standardRegistry.rules`, so `Optimizer.optimize` selection
-- (and therefore an audited `Evidence` entry for this topic) is not applicable here.

end SummonDB.Tests.Coverage.StreamNoopUpdateFilter
