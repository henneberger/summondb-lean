import SummonDB.Stream.Updates
import SummonDB.Verification.Coverage

/-!
# `stream.signed-union-cancel` — opposite signed union branches cancel

-- GAP: No registered rule. `SummonDB/Rules/Stream/Registry.lean` registers only
-- `stream.filter-fuse`, `stream.calc-fuse`, `stream.exchange-elide`, `stream.calc-trivial`,
-- `stream.streamjoin-on-pushdown`, `stream.left-join-redundant-outer-on-elim`,
-- `stream.eq-class-neq-dedup`, the join-width topic rule and `stream.const-anti-join-count`.
-- The string `"stream.signed-union-cancel"` occurs in production only as the doc comment on
-- `Delta.signedUnion_cancel_equiv` (`SummonDB/Stream/Updates/Distinct.lean:32`), so there is no
-- registered rule ID, no `Rule`, and no `Optimizer` candidate for this topic. Consequently no
-- `Evidence` entry is emitted (the registered-rule scope of the topic is unsupported).

The closest real production primitive is the signed-delta algebra, plus the `Commit`
consolidation path that performs the cancellation at commit time. This file is an executable
contract test on exactly that primitive:

* `Delta.Equiv` (`∀ r, weight d₁ r = weight d₂ r`) is invariant under cancelling a branch
  against its inverse `Delta.neg d`, so a plan may drop the pair without changing the state.
* `Commit.changes` performs the cancellation during consolidation while `Commit.fresh` still
  retains both batches, so the cancellation is only visible after consolidation.
* Boundaries that must *not* cancel: a non-inverse pair, an over-cancelling extra positive
  copy, and an inverse pair split across two commit boundaries (scope discipline).
-/

namespace SummonDB.Tests.Coverage.StreamSignedUnionCancel
open DAG Verification SummonDB.Stream

/-! ### Signed-delta fixture -/

/-- A positive branch. -/
private def d1 : Delta := [⟨[1], 1⟩]
/-- A second, distinct positive branch. -/
private def d2 : Delta := [⟨[2], 1⟩]
/-- The branch that is added and later retracted. -/
private def d : Delta := [⟨[3], 1⟩]

/-- `d₁ + d` followed by `d₂ - d`: the topic's "before" plan. -/
private def before : Delta := (d1 ++ d) ++ (d2 ++ Delta.neg d)
/-- The cancelled normal form "after". -/
private def after : Delta := d1 ++ d2

/-! ### Cancellation preserves every multiplicity -/

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
/-- The cancellation is a real `Equiv`, not a weight equality at one row: it holds for every
row, the retracted branch leaves zero net multiplicity, both surviving branches keep theirs,
an extra positive copy of the cancelled branch is *not* over-cancelled, and a non-inverse
pair is *not* cancelled. -/
theorem regression :
    Delta.Equiv before after ∧
    Delta.sameWeights before after = true ∧
    Delta.sameWeights (Delta.compact before) (Delta.compact after) = true ∧
    Delta.weight before [1] = 1 ∧
    Delta.weight before [2] = 1 ∧
    Delta.weight before [3] = 0 ∧
    Delta.weight after [1] = 1 ∧
    Delta.weight after [2] = 1 ∧
    Delta.weight after [3] = 0 ∧
    Delta.Equiv ((d1 ++ d1) ++ (d2 ++ Delta.neg d)) [⟨[1], 2⟩, ⟨[2], 1⟩, ⟨[3], -1⟩] ∧
    ¬ Delta.Equiv ((d1 ++ d) ++ (d2 ++ Delta.neg d1)) after := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, ?_, ?_⟩
  · intro r
    simp only [before, after, Delta.weight_append, Delta.weight_neg]
    omega
  · intro r
    simp only [d1, d2, d, Delta.weight_append, Delta.weight_neg, Delta.weight_cons,
      Delta.weight_nil, Delta.weight_singleton]
    split_ifs <;> omega
  · intro h
    have h1 := h [1]
    exact absurd h1 (by decide +kernel)

/-- The topic's law `(d₁ + d) + (d₂ - d) ≡ d₁ + d₂` for arbitrary deltas: this is exactly the
equivalence that licenses dropping the inverse pair inside one scope. -/
private theorem cancel_any (a b c : Delta) :
    Delta.Equiv ((a ++ c) ++ (b ++ Delta.neg c)) (a ++ b) :=
  fun r => Delta.signedUnion_cancel_equiv a b c r

/-- Cancellation also survives consolidation: the compact normal forms stay equivalent, which
is what a planner may rely on when the branches are merged before the boundary. -/
private theorem cancel_compact (a b c : Delta) :
    Delta.Equiv (Delta.compact ((a ++ c) ++ (b ++ Delta.neg c))) (Delta.compact (a ++ b)) :=
  fun r => by
    simp only [Delta.weight_compact]
    exact Delta.signedUnion_cancel_equiv a b c r

/-- Landing the cancellation at a snapshot boundary does not change the snapshot: both the
uncancelled and the reduced delta produce multiplicatively identical snapshots. -/
theorem boundary_equivalence :
    ((Snapshot.ofTable [[1], [2], [.null], [.null]]).apply before).Equiv
      ((Snapshot.ofTable [[1], [2], [.null], [.null]]).apply after) := by
  intro r
  simp only [Snapshot.weight_apply]
  have h := Delta.signedUnion_cancel_equiv d1 d2 d r
  rw [show before = (d1 ++ d) ++ (d2 ++ Delta.neg d) from rfl,
      show after = d1 ++ d2 from rfl, h]

/-! ### Duplicate rows and NULLs -/

/-- `[7]` added twice and retracted twice, a NULL row, and a duplicated non-NULL row. -/
private def tricky : Delta := [⟨[.null], 1⟩, ⟨[7], 2⟩, ⟨[7], -2⟩, ⟨[4, 4], 2⟩]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
/-- The inverse pair cancels the full multiplicity of `[7]` (`2` vs `-2`), while the NULL row
and the duplicate row keep theirs: a NULL is not used to cancel an ordinary value, and the
cancellation is by signed weight, not by syntactic row occurrence. -/
theorem duplicate_and_null_rows :
    Delta.weight tricky [7] = 0 ∧
    Delta.weight (Delta.compact tricky) [7] = 0 ∧
    Delta.weight tricky [.null] = 1 ∧
    Delta.weight (Delta.compact tricky) [.null] = 1 ∧
    Delta.weight tricky [4, 4] = 2 ∧
    Delta.weight (Delta.compact tricky) [4, 4] = 2 ∧
    Delta.sameWeights tricky [⟨[.null], 1⟩, ⟨[4, 4], 2⟩] = true ∧
    ¬ Delta.sameWeights tricky [⟨[.null], 1⟩, ⟨[4, 4], 2⟩, ⟨[7], 1⟩] := by decide +kernel

/-- Empty data: cancelling empty branches is a no-op on both sides. -/
private theorem empty_data :
    Delta.Equiv (([] ++ ([] : Delta)) ++ ([] ++ Delta.neg [])) [] ∧
    Delta.weight (Delta.neg ([] : Delta)) [1] = 0 ∧
    (Delta.compact ([] : Delta)).isEmpty = true := by
  refine ⟨Delta.signedUnion_cancel_equiv [] [] [], by decide +kernel, by decide +kernel⟩

/-! ### Shared consumers observe the same state -/

private def consumerA (x : Delta) : Int := Delta.weight x [1]
private def consumerB (x : Delta) : Int := Delta.weight x [2]

set_option maxHeartbeats 1000000 in
/-- Two independent readers of the delta stream see the same values before and after the
cancellation, so shared consumers are unaffected by dropping the pair. -/
theorem shared_consumers :
    consumerA before = consumerA after ∧
    consumerB before = consumerB after ∧
    Delta.totalWeight before = Delta.totalWeight after := by
  refine ⟨?_, ?_, ?_⟩
  · simp [consumerA, before, after, Delta.weight_append, Delta.weight_neg]
  · simp [consumerB, before, after, Delta.weight_append, Delta.weight_neg]
  · simp [before, after, Delta.totalWeight_append, Delta.totalWeight_neg]

/-! ### The production consolidation path: `Commit.changes` -/

/-- One logical boundary holding `+d` and `-d` as two distinct batch IDs. -/
private def committed : Commit :=
  { base := Snapshot.ofTable [[1], [2], [.null], [.null]],
    batches := [⟨1, d⟩, ⟨2, Delta.neg d⟩] }

/-- A boundary whose batches are *not* an inverse pair. -/
private def nearMiss : Commit :=
  { base := Snapshot.ofTable [[1]],
    batches := [⟨1, d⟩, ⟨2, Delta.neg d1⟩] }

/-- Two distinct positive batches in one boundary (nothing to cancel). -/
private def splitScope : Commit :=
  { base := Snapshot.ofTable [[1], [2]],
    batches := [⟨1, d⟩, ⟨2, d2⟩] }

/-- The same inverse pair split across two separate one-batch commits: no cross-boundary
cancellation is performed. -/
private def scopeOne : Commit := { base := Snapshot.ofTable [[1]], batches := [⟨1, d⟩] }
private def scopeTwo : Commit := { base := Snapshot.ofTable [[1]], batches := [⟨2, Delta.neg d⟩] }

/-- At-least-once replay of one batch id together with an inverse pair. -/
private def replay : Commit :=
  { base := Snapshot.ofTable [[1]],
    delivery := .atLeastOnce,
    batches := [⟨1, d⟩, ⟨1, Delta.neg d⟩, ⟨2, d2⟩] }

private def emptyCommit : Commit := { base := Snapshot.empty, batches := [] }

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
/-- `Commit.changes` is the production consolidation step that performs the cancellation:
the inverse pair inside one boundary consolidates to the empty delta, `fresh` still holds
both batches, the materialised state is unchanged, and `mode []` is `append`. -/
theorem commit_cancellation :
    committed.fresh = [d, Delta.neg d] ∧
    committed.changes = [] ∧
    committed.current.toTable.Perm committed.base.toTable ∧
    committed.mode [] = .append ∧
    committed.sink [] = committed.base.toTable := by
  have hch : committed.changes = [] := by decide +kernel
  have hmode : committed.mode [] = .append := by simp [Commit.mode, hch]
  refine ⟨by decide +kernel, hch, ?_, hmode, ?_⟩
  · rw [Commit.current, hch]
    exact by decide +kernel
  · simp [Commit.sink, hmode, hch]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
/-- The near misses of the production consolidation path: a non-inverse pair keeps its rows,
two positive batches keep both, an inverse pair split across two boundaries is not cancelled
by either boundary, the empty commit stays empty, and at-least-once replay drops the
duplicated batch id while the remaining inverse pair still cancels. -/
theorem commit_near_misses :
    nearMiss.changes ≠ [] ∧
    Delta.weight nearMiss.changes [3] = 1 ∧
    Delta.weight nearMiss.changes [1] = -1 ∧
    splitScope.changes ≠ [] ∧
    Delta.weight splitScope.changes [3] = 1 ∧
    Delta.weight splitScope.changes [2] = 1 ∧
    scopeOne.changes = d ∧
    scopeTwo.changes = Delta.neg d ∧
    Delta.weight scopeOne.changes [3] = 1 ∧
    Delta.weight scopeTwo.changes [3] = -1 ∧
    ¬ Delta.Equiv scopeOne.changes ([] : Delta) ∧
    ¬ Delta.Equiv scopeTwo.changes ([] : Delta) ∧
    (emptyCommit.changes = [] ∧ emptyCommit.current.toTable = [] ∧
      emptyCommit.sink [] = []) ∧
    replay.fresh = [d, d2] ∧
    Delta.sameWeights replay.changes (Delta.compact (d ++ d2)) = true := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩,
    by decide +kernel, by decide +kernel⟩
  · intro h
    have h1 := h [3]
    exact absurd h1 (by decide +kernel)
  · intro h
    have h1 := h [3]
    exact absurd h1 (by decide +kernel)

/-! ### Explicit guard exercise of the same boundaries -/

#guard Delta.weight before [1] == 1 && Delta.weight before [2] == 1 &&
  Delta.weight before [3] == 0
#guard Delta.weight after [1] == 1 && Delta.weight after [2] == 1 &&
  Delta.weight after [3] == 0
#guard Delta.sameWeights before after
#guard Delta.sameWeights (Delta.compact before) (Delta.compact after)
#guard !Delta.sameWeights ((d1 ++ d) ++ (d2 ++ Delta.neg d) ++ d) after
#guard Delta.weight ((d1 ++ d1) ++ (d2 ++ Delta.neg d)) [1] == 2
#guard !Delta.sameWeights before ((d1 ++ d) ++ (d2 ++ Delta.neg d1))
#guard Delta.weight (Delta.compact ((d1 ++ d) ++ (d2 ++ Delta.neg d))) [3] == 0

#guard committed.changes == [] && committed.fresh.length == 2
#guard committed.mode [] == .append
#guard committed.sink [] == committed.base.toTable
#guard nearMiss.changes != [] && nearMiss.fresh.length == 2
#guard Delta.weight nearMiss.changes [3] == 1 && Delta.weight nearMiss.changes [1] == -1
#guard splitScope.changes != [] && Delta.weight splitScope.changes [3] == 1
#guard scopeOne.changes == d && scopeTwo.changes == Delta.neg d
#guard replay.fresh.length == 2 && replay.fresh == [d, d2]
#guard emptyCommit.changes == [] && emptyCommit.sink [] == []

end SummonDB.Tests.Coverage.StreamSignedUnionCancel
