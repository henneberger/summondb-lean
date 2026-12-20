import SummonDB.Stream.Updates
import SummonDB.Stream.Maintenance

/-! # `stream.vdbe-compiled-ivm` — Z-set delta incremental view maintenance

## GAP: what this topic claims is not implemented

The topic scope describes a **VDBE bytecode compiler**: a DBSP operator DAG compiled
into embedded database bytecode that executes synchronously inside the writing
transaction, updating materialized-view B-trees and auxiliary value-multiset B-trees
for retractable `MIN`/`MAX`.  None of that exists in production:

-- GAP: no VDBE / bytecode emitter or interpreter exists anywhere under `SummonDB`.
-- GAP: the rule id `stream.vdbe-compiled-ivm` and a `stream.vdbe-*` rule/topic are absent;
--       the Stream rule family is `SummonDB.DAG.streamFamily` and none of its ids mention
--       VDBE or compiled incremental view maintenance.
-- GAP: no materialized-view B-tree and no auxiliary value-multiset B-tree exist;
--       `SummonDB.Stream.GroupAggView` maintains only linear `COUNT(*)`/`COUNT(e)`/`SUM`/`AVG`
--       accumulators, and `appendOnlyMinStep`/`appendOnlyMaxStep` are append-only (hence not
--       retraction-safe `MIN`/`MAX`).
-- GAP: `SummonDB.Stream.Maintenance` carries optional serving stores and no bytecode program,
--       and nothing in this module drives it, so no transaction-atomic execution path is tested.

Because no real registered rule or bytecode backend backs this topic, this module supplies
no `Evidence` entry.  It is a focused executable contract test on the closest real
production primitive: the Z-set **delta-operator layer**
(`SummonDB.Stream.Snapshot` / `Delta` signed `+1/-1` multiplicity changes, `Snapshot.apply`,
`Snapshot.distinct` + `Snapshot.distinctDelta`, `Snapshot.join` + `Delta.joinDelta`,
`GroupAggView.step`).  That layer is exactly the algebra a bytecode compiler would emit
for, and it does satisfy the real contract asserted below: a view maintained **only** by
pushing weighted deltas through each operator -- never recomputed from scratch -- stays
bag-equivalent (`List.Perm`) to a **from-scratch** batch recomputation on the updated
snapshot at every point of the activity trace.  All other parts of the scope are
unverified and recorded as gaps above.
-/

namespace SummonDB.Tests.Coverage.StreamVdbeCompiledIvm

open SummonDB.Stream

/-! ## Fixtures -/

`baseTable` deliberately contains a duplicate `[9]`, a `NULL` row, and no `[7]`.
`rightTable` deliberately contains a `NULL` and an unmatched `[7]`. -/

private def baseTable : Table := [[9], [1], [9], [.null]]
private def rightTable : Table := [[1], [.null], [7]]
private def aggTable : Table := [[1, 10], [1, 20], [2, 5]]

private def joinPred : Pred := .eq (.col 0) (.col 1)
private def aggKeys : List Expr := [.col 0]
private def aggValue : Expr := .col 1
private def keepAll : Pred := .const true

private def baseSnap : Snapshot := Snapshot.ofTable baseTable
private def rightSnap : Snapshot := Snapshot.ofTable rightTable
private def aggSnap : Snapshot := Snapshot.ofTable aggTable
private def emptySnap : Snapshot := Snapshot.ofTable ([] : Table)

/-! ## Independent hand-written expected tables

Every expected value is written from the fixture by hand, never produced by running the
operator under test. -/

/-- `DISTINCT` over `baseTable`: one `[1]`, one `[9]`, one `[.null]`. -/
private def baselineDistinct : Table := [[1], [9], [.null]]
/-- Inner join of `baseTable` with `rightTable` on `col 0 = col 1`: only `[1]` matches;
`[.null] = [.null]` is not true under 3-valued `test`, and `[7]` is unmatched. -/
private def baselineJoin : Table := [[1, 1]]
/-- `GROUP BY col 0` with `SUM(col 1)`: group `1` = 10 + 20 = 30, group `2` = 5. -/
private def baselineAgg : Table := [[1, 30], [2, 5]]

/-! ## Delta activity trace

One weighted `(+1/-1)` batch mimicking `On UPDATE` together with an insert, a delete and
a `NULL` toggle.  Notes: the `[1]` insert is a duplicate insert (multiplicity 1 -> 2), the
`[9]` delete retracts one of two copies, and `[7]` is brand new. -/

private def delta : Delta :=
  Delta.insert [1] ++ Delta.delete [9] ++ Delta.insert [.null] ++ Delta.insert [7]

/-- `baseTable` + `delta` = `[1]`(x2), `[9]`(x1), `[.null]`(x2), `[7]`(x1). -/
private def expectedDistinctStep : Table := [[1], [7], [9], [.null]]
/-- The join output gains a second copy of the matching pair. -/
private def expectedJoinStep : Table := [[1, 1], [1, 1]]
/-- Group `1` gains the row `[1, 10]` plus the duplicate `[1, <value of [1]>]`; the fixture
value column of `[1]` is absent, so only `[1, 10]` contributes 10. -/
private def expectedAggLookup1 : Int × Int × ℚ := (2, 2, 40)

/-! ## Delta maintainers -- these never recompute from scratch -/

private def distinctStep : Snapshot :=
  baseSnap.distinct.apply (Snapshot.distinctDelta baseSnap delta)

private def joinStep : Snapshot :=
  (Snapshot.join joinPred baseSnap rightSnap).apply
    (Delta.joinDelta joinPred baseSnap rightSnap delta ([] : Delta))

private def aggView0 : GroupAggView :=
  GroupAggView.init aggKeys keepAll aggValue aggSnap

private def aggView1 : GroupAggView := aggView0.step delta

/-! ## The contract theorem

Maintaining by delta pushdown (left) equals recomputing from scratch on the updated
snapshot (right), for `DISTINCT` and bilinear inner join, and the maintained states stay
valid.  The right-hand sides are the production batch operators
`(s.apply d).toTable.eraseDups` and `joinRows .inner`, so the two sides are independent. -/

/-- Applicability of `delta` to the baseline snapshot (needed by the distinct law). -/
private theorem delta_applicable : delta.Applicable baseSnap := by
  intro r
  unfold delta
  simp only [List.append_assoc, Delta.weight_append, Delta.weight_insert, Delta.weight_delete]
  split <;> split <;> split <;> split <;> omega

/-- **Contract.**  `DISTINCT` and bilinear inner join maintain by `+1/-1` delta pushdown
to exactly the same bag as a from-scratch batch recomputation on the updated snapshot. -/
theorem no_recompute_matches_batch :
    distinctStep.Valid ∧
    distinctStep.toTable.Perm (baseSnap.apply delta).toTable.eraseDups ∧
    joinStep.Valid ∧
    joinStep.toTable.Perm
      (joinRows .inner joinPred (baseSnap.apply delta).toTable rightSnap.toTable) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Snapshot.apply_valid (Snapshot.applicable_distinctDelta baseSnap delta)
  · exact Snapshot.distinct_incremental_perm delta_applicable
  · exact Snapshot.apply_valid
      (Snapshot.applicable_joinDelta joinPred delta_applicable
        (fun r => by simp))
  · have h := Snapshot.join_incremental_perm joinPred delta_applicable (fun r => by simp)
    simpa [joinStep] using h

/-! ## Independent concrete regression

Hand-written before/after tables plus the positive/negative boundary controls: no-op
delta, duplicate insert, a near-miss retraction, underflow rejection, `NULL` handling and
the empty relation. -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem concrete_regression :
    -- hand-written baselines are reproducced
    baseSnap.distinct.toTable.Perm baselineDistinct ∧
    (Snapshot.join joinPred baseSnap rightSnap).toTable.Perm baselineJoin ∧
    aggView0.lookup [1] = (2, 2, 30) ∧
    aggView0.lookup [2] = (1, 1, 5) ∧
    aggView0.readCells [1] = (.num 2, .num 30, .num 15) ∧
    aggView0.readCells [2] = (.num 1, .num 5, .num 5) ∧
    -- the delta-maintained states equal the independently written fresh expectations
    distinctStep.toTable.Perm expectedDistinctStep ∧
    joinStep.toTable.Perm expectedJoinStep ∧
    aggView1.lookup [1] = expectedAggLookup1 ∧
    aggView1.lookup [2] = (1, 1, 5) ∧
    -- boundary: the empty delta is a no-op for every operator
    (Snapshot.distinctDelta baseSnap ([] : Delta)).isEmpty = true ∧
    (baseSnap.distinct.apply (Snapshot.distinctDelta baseSnap ([] : Delta))).toTable.Perm
      baselineDistinct ∧
    aggView0.step ([] : Delta) = aggView0 ∧
    -- boundary: inserting a duplicate of a present row emits no `DISTINCT` transition
    Delta.weight (Snapshot.distinctDelta baseSnap (Delta.insert [.null])) [.null] = 0 ∧
    -- near miss: retracting one of two copies also emits no `DISTINCT` transition
    Delta.weight (Snapshot.distinctDelta baseSnap (Delta.delete [9])) [9] = 0 ∧
    -- near miss: retracting the *only* copy does emit `-1`
    Delta.weight (Snapshot.distinctDelta baseSnap (Delta.delete [1])) [1] = -1 ∧
    -- near miss: inserting a brand-new row emits `+1`
    Delta.weight (Snapshot.distinctDelta baseSnap (Delta.insert [7])) [7] = 1 ∧
    -- negative control: deleting an absent row is not applicable to the baseline
    (Delta.delete [7]).applicableBool baseSnap = false ∧
    -- positive control: deleting a present row is applicable
    (Delta.delete [1]).applicableBool baseSnap = true ∧
    -- `NULL` is matched by neither `DISTINCT` thresholding nor the `.eq` join
    (baseSnap.distinct.weight [.null]) = 1 ∧
    (Snapshot.join joinPred baseSnap rightSnap).weight [.null, .null] = 0 ∧
    -- empty relation: distinct / join / aggregate over zero rows
    emptySnap.distinct.toTable = ([] : Table) ∧
    (Snapshot.join joinPred emptySnap rightSnap).toTable = ([] : Table) ∧
    (GroupAggView.init aggKeys keepAll aggValue emptySnap).lookup [1] = (0, 0, 0) := by
  decide

/-! ## Executable `#guard` checks (independent of `concrete_regression`) -/

#guard delta.applicableBool baseSnap == true
-- The maintained distinct view carries exactly the four remaining distinct rows.
#guard distinctStep.toTable.length == 4
#guard expectedDistinctStep.all (fun r => distinctStep.weight r == 1)
-- The join output has two rows, both the single matching pair.
#guard joinStep.toTable.length == 2
#guard joinStep.weight [1, 1] == 2
#guard joinStep.weight [.null, .null] == 0
#guard joinStep.weight [7, 7] == 0
-- Grouped linear accumulators survive the delta; an untouched group is unchanged.
#guard aggView1.lookup [1] == expectedAggLookup1
#guard aggView1.lookup [2] == (1, 1, 5)
#guard aggView1.lookup [99] == (0, 0, 0)
-- Group vanishing: retracting every row of a group drops it.
#guard (aggView1.step (Delta.delete [2, 5])).lookup [2] == (0, 0, 0)
-- Empty-delta no-op for the distinct maintainer.
#guard (Snapshot.distinctDelta baseSnap ([] : Delta)).isEmpty == true
-- Underflow control.
#guard (Delta.delete [7]).applicableBool baseSnap == false
-- Empty-relation controls.
#guard emptySnap.distinct.toTable == []
#guard (Snapshot.join joinPred emptySnap rightSnap).toTable == []

end SummonDB.Tests.Coverage.StreamVdbeCompiledIvm
