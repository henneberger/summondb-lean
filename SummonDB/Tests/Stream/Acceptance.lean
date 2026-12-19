import SummonDB.Stream.Updates

namespace SummonDB.Tests.Stream.Acceptance

open SummonDB
open SummonDB.Stream

/-! ## Fixtures -/

private def r1 : Row := [1]
private def r4 : Row := [4]
private def r5 : Row := [5]
private def r8 : Row := [8]
private def rNull : Row := [.null]

private def initialTable : Table := [r1, r4, r4, r5, rNull, rNull]
private def initialSnap : Snapshot := Snapshot.ofTable initialTable

private def pGt4 : Pred := .gt (.col 0) (.lit 4)
private def pIsNull : Pred := .isNull (.col 0)
private def pNotGt4 : Pred := .neg pGt4
private def pEqNull : Pred := .notDistinct (.col 0) (.lit .null)

/-! ## Signed Multiplicity Consolidation & Equivalence Tests -/

#guard initialSnap.validBool == true
#guard initialSnap.weight r4 == 2
#guard initialSnap.weight rNull == 2
#guard initialSnap.weight r8 == 0
#guard Delta.totalWeight initialSnap.entries == 6

-- Duplicate keys and zero weights consolidate cleanly.
private def noisyDelta : Delta :=
  [⟨r4, 1⟩, ⟨r8, 2⟩, ⟨r4, -1⟩, ⟨r5, 0⟩, ⟨r8, -1⟩]

#guard Delta.canonicalBool noisyDelta == false
#guard Delta.canonicalBool (Delta.compact noisyDelta) == true
#guard Delta.sameWeights noisyDelta [⟨r8, 1⟩] == true
#guard Delta.compact (Delta.upsert r4 r4) == []
#guard Delta.compact (noisyDelta ++ Delta.neg noisyDelta) == []
#guard Delta.totalWeight (Delta.upsert r4 r8) == 0

/-! ## Snapshot Invariants: Duplicate Deletes, Upserts, and Underflow Rejection -/

-- Delete one copy of a duplicate row (r4 had multiplicity 2 -> 1).
private def dDelDup : Delta := Delta.delete r4
#guard dDelDup.applicableBool initialSnap == true
#guard (initialSnap.apply dDelDup).validBool == true
#guard (initialSnap.apply dDelDup).weight r4 == 1
#guard ((initialSnap.apply dDelDup).toTable.count r4) == 1

-- Delete both copies of r4 -> multiplicity becomes 0 and entry is dropped from canonical form.
private def dDelBoth : Delta := [⟨r4, -2⟩]
#guard dDelBoth.applicableBool initialSnap == true
#guard (initialSnap.apply dDelBoth).weight r4 == 0
#guard !((initialSnap.apply dDelBoth).entries.map Change.row).contains r4

-- Negative cases: underflow deletes and invalid snapshots are rejected.
#guard (Delta.singleton r1 (-2)).applicableBool initialSnap == false
#guard (Delta.delete r8).applicableBool initialSnap == false
#guard (Delta.upsert r8 r1).applicableBool initialSnap == false
#guard (Delta.upsert r8 r8).applicableBool initialSnap == true

private def badSnapNeg : Snapshot := ⟨[⟨r1, -1⟩]⟩
private def badSnapZero : Snapshot := ⟨[⟨r1, 0⟩]⟩
private def badSnapDup : Snapshot := ⟨[⟨r1, 1⟩, ⟨r1, 1⟩]⟩
#guard badSnapNeg.validBool == false
#guard badSnapZero.validBool == false
#guard badSnapDup.validBool == false

-- Table diff round-trip from old table to new table.
private def updatedTable : Table := [r4, r5, r5, r8, rNull]
private def diffToUpdated : Delta := Delta.diffTable initialTable updatedTable
#guard diffToUpdated.applicableBool initialSnap == true
#guard Snapshot.sameWeights (initialSnap.apply diffToUpdated) (Snapshot.ofTable updatedTable) == true

/-! ## Incremental Filter Correctness & 3VL NULL Semantics -/

-- Initial filter view for `col 0 > 4` drops r1, r4, and NULLs (3VL UNKNOWN).
private def viewGt4 : FilterView := FilterView.init pGt4 initialSnap
#guard viewGt4.output.validBool == true
#guard viewGt4.output.weight r5 == 1
#guard viewGt4.output.weight r4 == 0
#guard viewGt4.output.weight rNull == 0

-- `NOT (col 0 > 4)` also drops NULLs because `¬ UNKNOWN = UNKNOWN`, keeping only r1 and r4 (×2).
private def viewNotGt4 : FilterView := FilterView.init pNotGt4 initialSnap
#guard viewNotGt4.output.weight r1 == 1
#guard viewNotGt4.output.weight r4 == 2
#guard viewNotGt4.output.weight r5 == 0
#guard viewNotGt4.output.weight rNull == 0

-- `IS NULL` and `IS NOT DISTINCT FROM NULL` keep both copies of `rNull`.
private def viewIsNull : FilterView := FilterView.init pIsNull initialSnap
private def viewEqNull : FilterView := FilterView.init pEqNull initialSnap
#guard viewIsNull.output.weight rNull == 2
#guard viewEqNull.output.weight rNull == 2
#guard Snapshot.sameWeights viewIsNull.output viewEqNull.output == true

-- Upsert crossing predicate boundary:
--   r4 -> r8 enters `col 0 > 4`; r5 -> r1 leaves `col 0 > 4`; delete one copy of rNull.
private def dCross : Delta :=
  Delta.upsert r4 r8 ++ Delta.upsert r5 r1 ++ Delta.delete rNull

#guard dCross.applicableBool initialSnap == true

private def stepCross := viewGt4.step dCross
private def batchAfterCross : Table := (initialSnap.apply dCross).toTable.filter (test pGt4)

#guard stepCross.1.output.validBool == true
#guard stepCross.1.output.weight r8 == 1
#guard stepCross.1.output.weight r5 == 0
#guard stepCross.1.output.weight r1 == 0
#guard Snapshot.sameWeights stepCross.1.output (Snapshot.ofTable batchAfterCross) == true
#guard Delta.sameWeights stepCross.2 [⟨r8, 1⟩, ⟨r5, -1⟩] == true

-- Retraction restores the view weights and cancels the emitted delta.
private def stepRetract := stepCross.1.step (Delta.neg dCross)
#guard Snapshot.sameWeights stepRetract.1.output viewGt4.output == true
#guard Delta.sameWeights (stepCross.2 ++ stepRetract.2) [] == true

-- Multi-batch stepping agrees with single combined batch.
private def batchSeq : List Delta :=
  [Delta.insert r8, Delta.insert r8, Delta.delete r8, Delta.upsert r4 r5]
private def multiRes := viewGt4.stepList batchSeq
private def singleRes := viewGt4.step batchSeq.flatten
#guard Snapshot.sameWeights multiRes.1.output singleRes.1.output == true
#guard Delta.sameWeights multiRes.2 singleRes.2 == true

/-! ## Replay and Delivery Assumptions (At-Least-Once vs Raw) -/

private def b1 : Batch := ⟨1, Delta.insert r8⟩
private def b2 : Batch := ⟨2, Delta.delete r4⟩
private def startBoundary : Boundary := Boundary.ofTable initialTable

-- At-least-once deduplicated replay (both immediate and delayed) is idempotent.
private def dedupOnce : Boundary := startBoundary.applyDedup b1
private def dedupReplayImmediate : Boundary := dedupOnce.applyDedup b1
private def dedupReplayLater : Boundary := (dedupOnce.applyDedup b2).applyDedup b1
private def dedupNoReplay : Boundary := dedupOnce.applyDedup b2

#guard dedupReplayImmediate == dedupOnce
#guard dedupReplayLater == dedupNoReplay
#guard dedupReplayLater.snapshot.weight r8 == 1
#guard dedupReplayLater.snapshot.weight r4 == 1

-- Negative case: raw replay without deduplication corrupts multiplicity.
private def rawOnce : Boundary := startBoundary.applyRaw b1
private def rawTwice : Boundary := rawOnce.applyRaw b1
#guard rawOnce.snapshot.weight r8 == 1
#guard rawTwice.snapshot.weight r8 == 2
#guard Snapshot.sameWeights rawTwice.snapshot rawOnce.snapshot == false

/-! ## Shared Producer / Multi-Consumer & DAG.eval Agreement -/

private def dbSnap : DBSnapshot := fun name =>
  if name == "items" then initialSnap else Snapshot.empty

private def dbDelta : DBDelta := fun name =>
  if name == "items" then dCross else []

private def dagFilterGt4 : DAG.Graph := [.filter pGt4 0, .scan "items"]
private def dagFilterIsNull : DAG.Graph := [.filter pIsNull 0, .scan "items"]

private def viewGt4After := (viewGt4.step (dbDelta "items")).1
private def viewIsNullAfter := (viewIsNull.step (dbDelta "items")).1

private def dagGt4Result : Table :=
  DAG.eval (DBSnapshot.toDB (DBSnapshot.apply dbSnap dbDelta)) dagFilterGt4
private def dagIsNullResult : Table :=
  DAG.eval (DBSnapshot.toDB (DBSnapshot.apply dbSnap dbDelta)) dagFilterIsNull

#guard Snapshot.sameWeights viewGt4After.output (Snapshot.ofTable dagGt4Result) == true
#guard Snapshot.sameWeights viewIsNullAfter.output (Snapshot.ofTable dagIsNullResult) == true
#guard viewIsNullAfter.output.weight rNull == 1

/-! ## Theorem Examples Exercising Proven Contracts -/

example (t : Table) : (Snapshot.ofTable t).toTable.Perm t :=
  Snapshot.toTable_ofTable_perm t

example (r : Row) (rest : Table) :
    ((Snapshot.ofTable (r :: r :: rest)).apply (Delta.delete r)).toTable.Perm (r :: rest) :=
  Snapshot.delete_duplicate_perm r rest

example (r : Row) :
    ¬ (Delta.singleton r (-2)).Applicable (Snapshot.ofTable [r]) :=
  Snapshot.delete_underflow_not_applicable r

example (p : Pred) (s : Snapshot) (d : Delta) (hd : d.Applicable s) :
    ((s.filter p).apply (Delta.filterPred p d)).toTable.Perm
      ((s.apply d).toTable.filter (test p)) :=
  Snapshot.filter_incremental_perm p hd

example (s : DBSnapshot) (d : DBDelta) (name : String) (p : Pred)
    (hs : (s name).Valid) (hd : (d name).Applicable (s name)) :
    ((FilterView.init p (s name)).step (d name)).1.output.toTable.Perm
      (DAG.eval (DBSnapshot.toDB (DBSnapshot.apply s d)) [.filter p 0, .scan name]) :=
  FilterView.step_eval_scan_sound s d name (FilterView.init p (s name)) hd
    (FilterView.init_invariant p hs)

example (s : Snapshot) (p₁ p₂ : Pred) (d : Delta) (hs : s.Valid) (hd : d.Applicable s) :
    ((FilterView.init p₁ s).step d).1.output.toTable.Perm ((s.apply d).toTable.filter (test p₁)) ∧
    ((FilterView.init p₂ s).step d).1.output.toTable.Perm ((s.apply d).toTable.filter (test p₂)) :=
  FilterView.shared_source_sound hd (FilterView.init_invariant p₁ hs) (FilterView.init_invariant p₂ hs)

example (st : Boundary) (b : Batch) (between : List Batch) :
    ((st.applyDedup b).applyDedupList between).applyDedup b =
      (st.applyDedup b).applyDedupList between :=
  Boundary.applyDedupList_replay_later st b between

example : ∃ (st : Boundary) (b : Batch),
    ¬ ((st.applyRaw b).applyRaw b).snapshot.Equiv (st.applyRaw b).snapshot :=
  Boundary.applyRaw_replay_not_idempotent

end SummonDB.Tests.Stream.Acceptance
