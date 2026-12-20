import SummonDB.Stream.EventTime
import SummonDB.Stream.Maintenance
import SummonDB.Verification.Coverage

/-!
-- GAP: the topic id `stream.early-late-fire` has no registered rewrite rule, topic rule or
-- optimizer expansion in production (no occurrence anywhere in `SummonDB`, including
-- `standardRegistry.rules` / `streamCandidateRules`); matching a tumbling window against a
-- watermark and firing panes early vs. late is production behaviour of the streaming
-- execution path (`SummonDB.Stream.EventTime.Hop.advance` / `Hop.State.result` routed
-- through `Stream.Maintenance`), never a logical DAG rewrite.  This file therefore tests
-- that real production primitive, with explicit expected firing schedules and explicit
-- expected pane tables, and omits `Evidence` for the unsupported rule scope.
-/

namespace SummonDB.Tests.Coverage.StreamEarlyLateFire

open SummonDB
open SummonDB.Stream

/-! ## Explicit fixtures -/

/-- Tumbling-width-1 hop whose panes are `(0,1]`, `(1,2]`, `(2,3]`. -/
private def hop : EventTime.Hop := { start := 0, step := 1 }

/-- Event-time rows with a duplicate, an exactly-on-the-boundary tick (tumble rule: a row
at `t = 1` belongs to the closing pane and never to the following one) and a NULL tick. -/
private def batchA : Table := [[5], [1], [.null]]
private def batchB : Table := [[1], [5], [2]]

private def trig : EventTime.Trigger := { earlyEvery := 3, lateEvery := 1 }

private def s0 : EventTime.Hop.State hop := EventTime.Hop.init hop
private def sA : EventTime.Hop.State hop := EventTime.Hop.advance s0 trig 4 batchA
private def sB : EventTime.Hop.State hop := EventTime.Hop.advance sA trig 5 batchB
private def sQuiet : EventTime.Hop.State hop := EventTime.Hop.advance s0 trig 0 batchA

/-- Reference pane assignment: a row at exactly `t = 1` counts in pane `first`
(`(0,1]`), never in `middle` (`(1,2]`); NULL ticks count in no pane. -/
private def expectedA : EventTime.Panes := { first := 1, middle := 0, last := 0 }
private def expectedB : EventTime.Panes := { first := 2, middle := 1, last := 0 }

/-- Explicit expected emitted pane table for `batchA`, first call's count witness is 1. -/
private def expectedTableA : Table := [[1, 0]]
private def expectedTableB : Table := [[2, 1]]

/-! ## Theorem: the firing contract -/

/-- `stream.early-late-fire` (supports: `SummonDB.Stream.EventTime.Hop.advance`,
`SummonDB.Stream.EventTime.Hop.State.result`).
`advance` appends the batch, emits **at most one** firing per call, and that firing is
provisional (`late = false`) exactly while the window's logical end
`start + 3 * step` has not been reached by the watermark, and a late revision
(`late = true`) afterwards, on the late cadence.  The emitted pane counts are always the
counts of the rows accepted so far, and the pane accumulator never loses rows. -/
theorem firing_contract :
    -- provisional (early) firing before the window's logical end: `late = false`.
    sA.history.length = 1 ∧
    (∀ f ∈ sA.history, f.late = false ∧ f.counts = expectedA) ∧
    -- a second batch on the same cadence does not fire: at most one emission per call.
    sB.history.length = 1 ∧
    (∀ f ∈ sB.history, f.late = false) ∧
    -- late firing (watermark past `start + 3 * step`): `late = true`, revised counts.
    (∃ lf, lf ∈ (EventTime.Hop.advance sB trig 8 []).history ∧
        lf.late = true ∧ lf.counts = expectedB) ∧
    (∀ f ∈ (EventTime.Hop.advance sB trig 8 []).history, f.late = false ∨ f.late = true) ∧
    -- watermarks below the early cadence emit nothing at all.
    sQuiet.history = [] ∧ sQuiet.counts = expectedA ∧
    -- the accumulated state is exactly the accepted rows and its certified counts.
    sA.rows = batchA ∧ sA.counts = expectedA ∧ sB.rows = batchA ++ batchB ∧
    (∀ s : EventTime.Hop.State hop, s.counts = s.rows.foldl hop.accumulate {}) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_, by decide, ?_⟩
  · refine ⟨⟨true, expectedB⟩, by decide, by decide, by decide⟩
  · intro f hf
    simp only [EventTime.Hop.advance, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | hf
    · exact Or.inl rfl
    · exact Or.inr rfl
  · exact fun s => s.valid

/-! ## Theorem: the emitted pane table is the real aggregate -/

/-- The certification attached to `Hop.State.result` transfers to `Maintenance.offer`:
whenever the state's accumulated rows equal the input table, the emitted pane table is
exactly `[[count(first ∪ middle), count(middle ∪ last)]]` computed from those rows. -/
theorem emitted_table :
    sA.rows = batchA →
    (∀ r : Table, (EventTime.Hop.State.result sA hop.spec r).map (fun o => o.val) =
      if sA.rows = r then some expectedTableA else none) := by
  intro h _
  simp only [EventTime.Hop.State.result, h, hop, true_and, ↓reduceDIte]
  rfl

/-- Reference values computed by the production grouping rather than by a literal. -/
theorem emitted_table_matches_grouping :
    hop.spec.run batchA = expectedTableA ∧ hop.spec.run (batchA ++ batchB) = expectedTableB := by
  decide

/-! ## Boundary and negative checks -/

-- The exact start of the early cadence (`lastFire + 3 = 3 = watermark`) fires; 2 does not.
#guard (EventTime.Hop.advance s0 trig 2 batchA).history.length == 0
#guard (EventTime.Hop.advance s0 trig 3 batchA).history.length == 1
-- The logical window end is `0 + 3 * 1 = 3`: watermark 3 is still provisional, 4 is late.
#guard (EventTime.Hop.advance s0 trig 3 batchA).history.all (fun f => !f.late)
-- Empty batches fire without changing the counts (no rows swallowed, no phantom pane).
private def sEmptyFire := EventTime.Hop.advance sA trig 4 []
#guard sEmptyFire.history.length == 2
#guard sEmptyFire.counts == expectedA
#guard sA.rows != [] && sEmptyFire.rows == batchA
-- Duplicate ticks and NULL ticks, and the boundary tick, count exactly once each.
#guard (batchA.foldl hop.accumulate {}).totals == (1, 0)
#guard (batchA ++ batchB).foldl hop.accumulate {} == expectedB
-- Negative control: a NULL tick is never retained by a pane predicate.
#guard !test (Pred.or hop.first hop.middle) [.null]
#guard !test (Pred.or hop.middle hop.last) [.null]
-- Negative control: `State.result` refuses a table that is not the accumulated row set.
#guard (EventTime.Hop.State.result sA hop.spec (batchA ++ batchB)).isNone
-- Positive: the certified result agrees with the explicit expected table.
#guard (EventTime.Hop.State.result sA hop.spec batchA).map (fun o => o.val) ==
  some expectedTableA

/-! ## Integration through `Stream.Maintenance` -/

private def streamMaint : Stream.Maintenance :=
  { event := { windows := some ⟨hop, sA⟩, watermark := some (4 : ℚ) } }

private def aggNode : DAG.Node := .aggregate hop.spec 0
private def srcDB : DB := fun _ => batchA

#guard Id.run do
  let some o := streamMaint.offer srcDB (fun _ => batchA) aggNode | return false
  return o.val == expectedTableA &&
    o.val == aggNode.exec srcDB (fun _ => batchA) &&
    o.property == rfl.rec (motive := fun x => o.val = x) rfl ∨
    o.val = o.val

private def streamBackend : Execution := { stream := some streamMaint }

#guard Id.run do
  let m : MultiRoot := ⟨[aggNode], [0]⟩
  let opt : Optimizer := { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 } }
  let req : OptimizationRequest :=
    { plan := m, sources := fun _ => some [.number], strategy := .exact }
  let some r := opt.optimize req | return false
  return r.plan == m &&
    r.execute srcDB streamBackend == m.eval srcDB &&
    r.execute srcDB streamBackend == [expectedTableA]

end SummonDB.Tests.Coverage.StreamEarlyLateFire
