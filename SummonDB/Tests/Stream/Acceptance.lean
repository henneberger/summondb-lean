import SummonDB.Stream.Updates
import SummonDB.Rules.Stream.Registry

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

/-! ## Bilinear Join Delta Law, Simultaneous Edits & Missing-Cross-Term Negative Guard -/

private def pEq01 : Pred := .eq (.col 0) (.col 1)
private def joinL0 : Table := [[1], [2], [2]]
private def joinR0 : Table := [[2], [3]]
private def sL0 : Snapshot := Snapshot.ofTable joinL0
private def sR0 : Snapshot := Snapshot.ofTable joinR0
private def jView0 : JoinView := JoinView.init pEq01 sL0 sR0

-- Initial join has `[2, 2]` with multiplicity 2 (two left 2s × one right 2).
#guard jView0.output.validBool == true
#guard jView0.output.weight [2, 2] == 2
#guard jView0.output.weight [1, 1] == 0

-- Simultaneous edit: insert `[4]` into BOTH sides, delete one `[2]` from left, insert `[1]` into right.
-- The cross term `ΔL ⋈ ΔR` must produce `[4, 4]`!
private def dLSimul : Delta := Delta.insert [4] ++ Delta.delete [2]
private def dRSimul : Delta := Delta.insert [4] ++ Delta.insert [1]
private def jStep1 := jView0.step dLSimul dRSimul
private def jFresh1 : Table :=
  joinRows .inner pEq01 (sL0.apply dLSimul).toTable (sR0.apply dRSimul).toTable

#guard jStep1.1.output.validBool == true
#guard jStep1.1.output.weight [4, 4] == 1
#guard jStep1.1.output.weight [1, 1] == 1
#guard jStep1.1.output.weight [2, 2] == 1
#guard Snapshot.sameWeights jStep1.1.output (Snapshot.ofTable jFresh1) == true

-- Negative control: omitting the cross term `ΔL ⋈ ΔR` misses `[4, 4]`.
private def linearOnlyDelta : Delta :=
  Delta.join pEq01 dLSimul sR0.entries ++ Delta.join pEq01 sL0.entries dRSimul
private def wrongJoinSnap : Snapshot := jView0.output.apply linearOnlyDelta
#guard wrongJoinSnap.weight [4, 4] == 0
#guard Snapshot.sameWeights wrongJoinSnap (Snapshot.ofTable jFresh1) == false

-- Empty simultaneous batch is a no-op.
#guard (jStep1.1.step [] []).2 == []
#guard Snapshot.sameWeights (jStep1.1.step [] []).1.output jStep1.1.output == true

-- Keyed anti-join / semi-join match count incremental update.
#guard Snapshot.matchCount pEq01 [2] sR0 == 1
#guard Snapshot.matchCount pEq01 [1] sR0 == 0
#guard Snapshot.matchCount pEq01 [1] (sR0.apply dRSimul) == 1
#guard Snapshot.matchCount pEq01 [4] (sR0.apply dRSimul) == 1

/-! ## Incremental Distinct Transitions, Threshold Elision & Signed Cancellation -/

private def dView0 : DistinctView := DistinctView.init initialSnap
#guard dView0.output.validBool == true
#guard dView0.output.weight r4 == 1
#guard dView0.output.weight rNull == 1

-- Inserting another copy of r4 (multiplicity 2 -> 3) emits empty distinct delta.
private def dStepDup := dView0.step (Delta.insert r4)
#guard Delta.sameWeights dStepDup.2 [] == true
#guard dStepDup.1.output.weight r4 == 1

-- Deleting one copy of r4 (3 -> 2) emits empty distinct delta; deleting remaining 2 (2 -> 0) emits -1.
private def dStepDel1 := dStepDup.1.step (Delta.delete r4)
#guard Delta.sameWeights dStepDel1.2 [] == true
private def dStepDel2 := dStepDel1.1.step [⟨r4, -2⟩]
#guard Delta.sameWeights dStepDel2.2 [⟨r4, -1⟩] == true
#guard dStepDel2.1.output.weight r4 == 0

-- Inserting a fresh row r8 (0 -> 1) emits +1.
private def dStepNew := dStepDel2.1.step (Delta.insert r8)
#guard Delta.sameWeights dStepNew.2 [⟨r8, 1⟩] == true
#guard Snapshot.sameWeights dStepNew.1.output
  (Snapshot.ofTable dStepNew.1.input.toTable.eraseDups) == true

-- Threshold elision idempotence & signed union cancellation.
#guard Snapshot.sameWeights initialSnap.distinct.distinct initialSnap.distinct == true
#guard Delta.sameWeights ((Delta.insert r1 ++ Delta.insert r4) ++
  (Delta.insert r5 ++ Delta.neg (Delta.insert r4))) (Delta.insert r1 ++ Delta.insert r5) == true

-- Append-only keep-first deduplication is prefix-stable.
private def kf1 := dedupKeepFirst [] [r1, r4, r4, r5]
private def kf2 := dedupKeepFirst kf1.1 [r4, r8, r1]
#guard kf1.1 == [r1, r4, r5]
#guard kf2.2 == [r8]
#guard kf2.1 == kf1.1 ++ kf2.2

/-! ## Incremental Grouped Aggregates, Monotonic Collapse & Skew Salting -/

-- Rows are `[groupKey, value]`.
private def aggInitTable : Table := [[1, 10], [1, 20], [2, 5], [2, .null]]
private def aggInitSnap : Snapshot := Snapshot.ofTable aggInitTable
private def gView0 : GroupAggView := GroupAggView.init [.col 0] (.const true) (.col 1) aggInitSnap

#guard gView0.lookup [1] == (2, 2, 30)
#guard gView0.lookup [2] == (2, 1, 5)
#guard gView0.readCells [1] == (.num 2, .num 30, .num 15)

-- Insert `[1, 30]` and delete `[2, 5]` (leaving only `[2, .null]` so SUM/AVG become NULL!).
private def aggDelta : Delta := Delta.insert [1, 30] ++ Delta.delete [2, 5]
private def gView1 : GroupAggView := gView0.step aggDelta
#guard gView1.lookup [1] == (3, 3, 60)
#guard gView1.readCells [1] == (.num 3, .num 60, .num 20)
#guard gView1.lookup [2] == (1, 0, 0)
#guard gView1.readCells [2] == (.num 1, .null, .null)

-- Delete remaining `[2, .null]` -> group `[2]` vanishes cleanly.
private def gView2 : GroupAggView := gView1.step (Delta.delete [2, .null])
#guard gView2.lookup [2] == (0, 0, 0)

-- Append-only monotonic MIN/MAX O(1) collapse.
#guard appendOnlyMinStep ((Aggregate.min (.col 1)).eval aggInitTable) (.col 1) [[1, 3]] == some 3
#guard appendOnlyMaxStep ((Aggregate.max (.col 1)).eval aggInitTable) (.col 1) [[1, 50]] == some 50

-- Skew salting: salted COUNT(*), SUM, COUNT(DISTINCT), and salted+replicated join.
private def rowSalt (r : Row) : Nat := r.length + (match r.head? with | some (.num q) => q.num.natAbs | _ => 0)
#guard ((saltBuckets 4 rowSalt aggInitTable).map SummonDB.count).sum == SummonDB.count aggInitTable
#guard ((saltBuckets 4 rowSalt aggInitTable).map fun b => (numbers (.col 1) b).sum).sum ==
  (numbers (.col 1) aggInitTable).sum
#guard ((saltBuckets 4 rowSalt initialTable).map fun b => b.eraseDups.length).sum ==
  initialTable.eraseDups.length
#guard saltedReplicatedJoin 4 rowSalt pEq01 joinL0 joinR0 == joinRows .inner pEq01 joinL0 joinR0

/-! ## Shared Arrangement, Checked Fallback & Trace Prefix Measurements -/

private def sharedArr0 : Arrangement := Arrangement.init [.col 0] aggInitSnap
private def sharedArr1 : Arrangement := sharedArr0.apply aggDelta
#guard (sharedArr1.lookupTable [1]).length == 3
#guard (sharedArr1.lookupTable [2]).length == 1

-- Checked snapshot: incremental fast path, underflow fallback, and stale-epoch fallback.
private def chk0 : CheckedSnapshot := CheckedSnapshot.ofTable 0 initialTable
private def chkInc := chk0.stepChecked 0 (Delta.insert r8) (initialTable ++ [r8])
private def chkUnderflow := chk0.stepChecked 0 (Delta.singleton r1 (-5)) initialTable
private def chkStale := chk0.stepChecked 99 (Delta.insert r8) (initialTable ++ [r8])
#guard chkInc.2 == .incremental
#guard chkUnderflow.2 == .fallbackUnderflow
#guard chkStale.2 == .fallbackStaleEpoch
#guard chkUnderflow.1.snap.validBool == true
#guard chkStale.1.snap.validBool == true

-- Trace prefix replay & work measurement against full recomputation.
private def filterTrace : List Delta :=
  [ Delta.insert r8
  , Delta.delete r4
  , []
  , Delta.upsert r5 r8
  , Delta.insert r1 ++ Delta.delete r1
  , Delta.delete r8 ]

private def filterMeas : TraceMeasurement := measureFilterTrace pGt4 initialTable filterTrace
#guard filterMeas.steps == 6
#guard filterMeas.allPrefixesExact == true
#guard filterMeas.totalIncrementalWork < filterMeas.totalFullRecomputeWork

private def joinTrace : List (Delta × Delta) :=
  [ (Delta.insert [4], Delta.insert [4])
  , (Delta.delete [2], [])
  , ([], Delta.insert [1])
  , ([], [])
  , (Delta.insert [5] ++ Delta.delete [5], Delta.insert [3])
  , (Delta.delete [4], Delta.delete [4]) ]

private def joinMeas : TraceMeasurement := measureJoinTrace pEq01 joinL0 joinR0 joinTrace
#guard joinMeas.steps == 6
#guard joinMeas.allPrefixesExact == true
#guard joinMeas.totalIncrementalWork < joinMeas.totalFullRecomputeWork

/-! ## Certified `streamCandidateRules` DAG Rewrite Witnesses (Positive, Negative, Diamond) -/

def streamSources : Schemas := fun _ => some [.number]
def streamDB : DB := fun _ => [[1], [5], [8], [.null]]

private def joinSeed : DAG.Node := .values [.number] [[1], [4], [5], [5], [.null]]

def streamWitnesses : List (String × DAG.Graph) :=
  [ ("stream.filter-fuse",
      [.filter (.gt (.lit 10) (.col 0)) 0, .filter (.gt (.col 0) (.lit 2)) 0, .scan "items"])
  , ("stream.calc-fuse",
      [.project [.col 0] 0, .filter (.gt (.col 0) (.lit 2)) 0, .scan "items"])
  , ("stream.exchange-elide",
      [.exchange .single 0, .scan "items"])
  , ("stream.calc-trivial",
      [.calc (.const true) [.col 0] 0, .scan "items"])
  , ("stream.streamjoin-on-pushdown",
      [.join .inner (.and pGt4 pEq01) 0 1, joinSeed, .scan "items"])
  , ("stream.left-join-redundant-outer-on-elim",
      [.filter pGt4 0, .join (.left 1) (.and pGt4 pEq01) 0 1, joinSeed, .scan "items"]) ]

#guard Id.run do
  let rhs := Pred.isNull (.col 1)
  let g : DAG.Graph := [.filter rhs 0, .join (.left 1) (.and rhs pEq01) 0 1, joinSeed, .scan "items"]
  let some p := DAG.CertifiedPlan.check streamSources (.single g) | return false
  let some r := DAG.streamCandidateRules.find? (·.id == "stream.left-join-redundant-outer-on-elim")
    | return false
  return (r.offer p.val).all (fun a => a.output.dag == p.val.dag)

#guard Id.run do
  let g : DAG.Graph := [.join .inner (.and (.isNull (.col 1)) pEq01) 0 1, joinSeed, .scan "items"]
  let some p := DAG.CertifiedPlan.check streamSources (.single g) | return false
  let some r := DAG.streamCandidateRules.find? (·.id == "stream.streamjoin-on-pushdown")
    | return false
  return (r.offer p.val).all (fun a => a.output.dag == p.val.dag)

private def exercisesStreamRule (r : DAG.Rule) : Bool := Id.run do
  let some (_, g) := streamWitnesses.find? (·.1 == r.id) | return false
  let some p := DAG.CertifiedPlan.check streamSources (.single g) | return false
  return (r.offer p.val).any fun a =>
    a.output.dag != p.val.dag && a.output.dag.eval streamDB == p.val.dag.eval streamDB

#guard streamWitnesses.length == DAG.streamCandidateRules.length
#guard DAG.streamCandidateRules.all exercisesStreamRule

-- Negative control: `stream.calc-trivial` does NOT fire on `.calc (.const false) ...`.
#guard Id.run do
  let g : DAG.Graph := [.calc (.const false) [.col 0] 0, .scan "items"]
  let some p := DAG.CertifiedPlan.check streamSources (.single g) | return false
  let some r := DAG.streamCandidateRules.find? (·.id == "stream.calc-trivial") | return false
  return (r.offer p.val).all fun a => a.output.dag == p.val.dag

-- Multi-root shared diamond with repeated roots preserved by `stream.filter-fuse`.
#guard Id.run do
  let m : DAG.MultiRoot :=
    ⟨[.filter (.gt (.lit 10) (.col 0)) 0, .filter (.gt (.col 0) (.lit 2)) 0, .scan "items"],
     [0, 1, 0]⟩
  let some p := DAG.CertifiedPlan.check streamSources m | return false
  let some r := DAG.streamCandidateRules.find? (·.id == "stream.filter-fuse") | return false
  return (r.offer p.val).any fun a =>
    a.output.dag != m && a.output.dag.eval streamDB == m.eval streamDB

/-! ## Additional Theorem Examples Exercising New Proven Contracts -/

example (p : Pred) (sL sR : Snapshot) (dL dR : Delta)
    (hL : dL.Applicable sL) (hR : dR.Applicable sR) :
    ((Snapshot.join p sL sR).apply (Delta.joinDelta p sL sR dL dR)).toTable.Perm
      (joinRows .inner p (sL.apply dL).toTable (sR.apply dR).toTable) :=
  Snapshot.join_incremental_perm p hL hR

example : ∃ (p : Pred) (sL sR : Snapshot) (dL dR : Delta),
    dL.Applicable sL ∧ dR.Applicable sR ∧
    ¬ ((Snapshot.join p sL sR).apply
        (Delta.join p dL sR.entries ++ Delta.join p sL.entries dR)).Equiv
        (Snapshot.join p (sL.apply dL) (sR.apply dR)) :=
  Snapshot.join_missing_cross_term_counterexample

example (s : Snapshot) (d : Delta) (hd : d.Applicable s) :
    (s.distinct.apply (Snapshot.distinctDelta s d)).toTable.Perm (s.apply d).toTable.eraseDups :=
  Snapshot.distinct_incremental_perm hd

example (p : Pred) (e : Expr) (s : Snapshot) (d : Delta) (hd : d.Applicable s) :
    finishAvg (Delta.aggNumCount p e s.entries + Delta.aggNumCount p e d).toNat
      (Delta.aggSum p e s.entries + Delta.aggSum p e d) =
      (Aggregate.avg e).eval ((s.apply d).toTable.filter (test p)) :=
  Snapshot.aggAvg_incremental_sound p e hd

example : ∃ (t₁ t₂ : Table),
    (Aggregate.min (.col 0)).eval t₁ = (Aggregate.min (.col 0)).eval t₂ ∧
    (Aggregate.min (.col 0)).eval (t₁.erase [1]) ≠ (Aggregate.min (.col 0)).eval (t₂.erase [1]) :=
  min_delete_breaks_o1_state

example (keys : List SortKey) (offset : Nat) (fetch : Option Nat) (s : Snapshot) (fresh : Table)
    (hc : KeysComparable (· ∈ s.toTable) keys)
    (huniq : KeyUniqueOn keys s.toTable)
    (hperm : s.toTable.Perm fresh) :
    limitRows fetch ((orderRows keys s.toTable).drop offset) =
      limitRows fetch ((orderRows keys fresh).drop offset) :=
  Snapshot.sort_restore_exact offset fetch hc huniq hperm

example : ∃ (t₁ t₂ : Table), t₁.Perm t₂ ∧ orderRows [{col := 0}] t₁ ≠ orderRows [{col := 0}] t₂ :=
  Snapshot.orderRows_ties_counterexample

end SummonDB.Tests.Stream.Acceptance
