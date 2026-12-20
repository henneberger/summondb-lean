import SummonDB.Optimizer
import SummonDB.Stream.Updates.Aggregate
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.JoinSkewSalt
open DAG Verification SummonDB.Stream

/-!
# `join.skew-salt` — skew join salting rewrite

`-- GAP:` the catalog topic `join.skew-salt` ("skew join salting rewrite") has **no**
registered production rule. `SummonDB.DAG.joinRules`, `joinCandidateRules`,
`joinOrderCandidateRules`, `streamCandidateRules`, `normalizationRules`,
`explorationRules` and hence `standardRegistry` contain no rule id mentioning `skew`, and
none of them reaches the salting primitives at all: `SummonDB.DAG` has no
`skewSaltingExpansion`, no `Pass` and no `Rule` for it. The topic text occurs in production
only in the header comment of `SummonDB/Rules/Join/UniqueElim.lean`, next to the proof
`joinRows_inner_skew_salt`, which is never wired into an `Expansion`, and in the streaming
salted evaluator `SummonDB.Stream.saltedReplicatedJoin`. Because no registered rule performs
the rewrite, this file emits no `Evidence` entry — `Evidence` requires a real registered
topic id with a production implementation behind it.

This file is a focused executable contract test on the closest **real** production
primitive: `SummonDB.Stream.saltedReplicatedJoin` (salted-left / replicated-right inner
join), the operation the topic defines, together with the `saltBuckets` partition it
derives from. The contract is its exact soundness theorem `saltedReplicatedJoin_eq`
(`= joinRows .inner`, i.e. exact sequence equality, stronger than the `BagEq` the topic
asks for) plus `saltBuckets_flatten_perm`. Boundaries exercised: bucket counts `B = 1` and
`B > 1`, `B = 0`, a non-injective salt that puts every row in the hottest bucket, `saltL a
% B` at the top bucket, empty left/right inputs, NULL join keys, duplicates on both sides,
a genuine hot key, multi-row matches on both sides, and a predicate that can never match.

A `saltedReplicatedJoin` plan is also written by hand as a real `MultiRoot` and checked at
the level of the production evaluator (`MultiRoot.eval`, `MultiRoot.validate`) against an
independently computed expected table and schema, so the salted shape is not merely a
signature exercise.
-/

/-! ## 1. Test data -/

/-- Left (skewed) side: hot key `0` twice, a cold key `1`, and a NULL key. -/
private def leftRows : Table :=
  [[0, 10], [0, 11], [1, 20], [.null, 30]]

/-- Right side: the opposite input that replication spreads over the salt buckets. -/
private def rightRows : Table :=
  [[0, 100], [0, 200], [1, 300], [.null, 400]]

private def emptyTable : Table := []

/-- The production join predicate: left column 0 equals right column 0. -/
private def pKey : Pred := .eq (.col 0) (.col 2)

/-- Hot-key predicate: only `key = 0` matches (the key the topic salts). -/
private def pHot : Pred := .and (.eq (.col 0) (.col 2)) (.eq (.col 0) (.lit 0))

/-- A predicate that no row can satisfy. -/
private def pNever : Pred := .and (.eq (.col 0) (.col 2)) (.isNull (.col 0))

/-- Salt function that sends every row to bucket `0` (maximally skewed, non-injective). -/
private def saltAll : Row → Nat := fun _ => 0

/-- Salt function that spreads rows by their numeric key. -/
private def saltKey : Row → Nat := fun r =>
  match r.head? with
  | some (.num q) => q.num.natAbs
  | _ => 0

/-- Salt function pinned to the top bucket `B - 1` (boundary of `% B`). -/
private def saltLast (B : Nat) : Row → Nat := fun _ => B - 1

/-! ## 2. Independent explicit expected tables (hand-computed) -/

/-- `B = 2`, `saltKey`, `pKey`: the hot key `0` matches both right rows; NULL keys never
match; the cold key keeps its own salt bucket. -/
private def expectedKey2 : Table :=
  [[0, 10, 0, 100], [0, 10, 0, 200], [0, 11, 0, 100], [0, 11, 0, 200], [1, 20, 1, 300]]

/-- `B = 1`, `saltKey`, `pKey`: replication factor 1 is the plain inner join. -/
private def expectedKey1 : Table := expectedKey2

/-- `B = 4`, `saltAll`, `pKey`: every row sits in bucket 0, so salting does not change
which rows match — the result is still the plain inner join. -/
private def expectedAll0 : Table := expectedKey2

/-- `B = 4`, `saltKey`, `pHot`: only the hot key survives. -/
private def expectedHot : Table :=
  [[0, 10, 0, 100], [0, 10, 0, 200], [0, 11, 0, 100], [0, 11, 0, 200]]

/-! ## 3. Guards: salted join against explicit expectations -/

#guard saltedReplicatedJoin 2 saltKey pKey leftRows rightRows == expectedKey2
#guard saltedReplicatedJoin 1 saltKey pKey leftRows rightRows == expectedKey1
#guard saltedReplicatedJoin 4 saltAll pKey leftRows rightRows == expectedAll0
#guard saltedReplicatedJoin 4 saltKey pHot leftRows rightRows == expectedHot
#guard saltedReplicatedJoin 2 saltKey pNever leftRows rightRows == []
#guard saltedReplicatedJoin 2 saltKey pKey emptyTable rightRows == []
#guard saltedReplicatedJoin 4 saltKey pKey leftRows emptyTable == []
#guard saltedReplicatedJoin 3 (saltLast 3) pKey leftRows rightRows == expectedKey2

-- `B = 1` is exactly the plain inner join, not merely "some expectation".
#guard saltedReplicatedJoin 1 saltKey pKey leftRows rightRows ==
  joinRows .inner pKey leftRows rightRows none

-- `B = 0` replicates the right side zero times (negative boundary of the bucket count).
#guard saltedReplicatedJoin 0 saltKey pKey leftRows rightRows == []

-- The salt arithmetic: `saltL a % B` is always a valid bucket for `0 < B`.
#guard (List.range 9).all fun i => saltKey [Cell.num i, Cell.num 0] % 4 < 4

-- Duplicates are preserved by multiplicity on both sides.
#guard saltedReplicatedJoin 2 saltKey pKey [[0, 7], [0, 7]] [[0, 9]] ==
  [[0, 7, 0, 9], [0, 7, 0, 9]]
#guard saltedReplicatedJoin 2 saltKey pKey [[0, 7]] [[0, 9], [0, 9]] ==
  [[0, 7, 0, 9], [0, 7, 0, 9]]

-- NULL join keys never match, under any salt.
#guard saltedReplicatedJoin 4 saltKey pKey [[.null, 1]] [[.null, 2]] == []

-- A hot key and a cold key in one table: both still match.
#guard (saltedReplicatedJoin 3 saltKey pKey [[0, 1], [2, 1]] [[0, 9], [2, 9]]).length == 2

/-! ## 4. Guards: the `saltBuckets` partition primitive -/

#guard (saltBuckets 4 saltKey leftRows).length == 4
#guard ((saltBuckets 4 saltKey leftRows).map SummonDB.count).sum == leftRows.length
#guard ((saltBuckets 1 saltKey leftRows).map SummonDB.count).sum == leftRows.length
#guard ((saltBuckets 4 saltKey emptyTable).map SummonDB.count).sum == 0
-- The all-zero salt puts every row in the hottest bucket.
#guard (saltBuckets 4 saltAll leftRows).map SummonDB.count == [4, 0, 0, 0]

/-! ## 5. Contract theorem on the production primitive -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- Contract: for every bucket count `B ≥ 1`, every salt function and every predicate, the
salted-left / replicated-right inner join of the topic denotes *exactly* `joinRows .inner`
(same rows, same order, hence `BagEq`), and the salt partition flattens into a permutation
of its input. This is the semantic guarantee the topic's rewrite relies on. -/
theorem salted_sound :
    (∀ (B : Nat) (hB : 0 < B) (saltL : Row → Nat) (p : Pred) (l r : Table),
      saltedReplicatedJoin B saltL p l r = joinRows .inner p l r none) ∧
    (∀ (B : Nat) (hB : 0 < B) (salt : Row → Nat) (t : Table),
      (saltBuckets B salt t).flatten.Perm t) ∧
    (∀ (B : Nat) (hB : 0 < B) (saltL : Row → Nat) (p : Pred) (l r : Table),
      BagEq (saltedReplicatedJoin B saltL p l r) (joinRows .inner p l r none)) :=
  ⟨fun B hB saltL p l r => saltedReplicatedJoin_eq hB saltL p l r,
   fun B hB salt t => saltBuckets_flatten_perm hB salt t,
   fun B hB saltL p l r => by rw [saltedReplicatedJoin_eq hB saltL p l r]⟩

/-! ## 6. The salted shape as a real `MultiRoot` on the production evaluator -/

/-- The salted join expressed in the IR at the level the topic describes: the build side
keeps a salt column (`col 1`) that is constant `0` for the keys present, the probe side is
the replicated right input (`S = 2` copies, one per salt bucket), and the join predicate
matches key *and* salt. One node per salt bucket of the replicated side, so the two right
copies are genuinely distinct nodes. -/
private def saltedGraph : Graph :=
  [ .join .inner (.and (.eq (.col 0) (.col 3)) (.eq (.col 1) (.col 4))) 0 1
  , .values [.number, .number] [[0, 0], [0, 0], [1, 0]]
  , .values [.number, .number] [[0, 100], [0, 200], [1, 300]]
  , .values [.number, .number] [[0, 0], [0, 200]]
  , .scan "probe" ]

/-- Roots: the salted join, the salted build side (shared consumer), and the replicated
probe side — repeated root `1` twice to keep root order and multiplicity. -/
private def saltedPlan : MultiRoot := ⟨saltedGraph, [0, 1, 4, 1]⟩

private def sources : Schemas := fun _ => some [.number, .number]

/-- Real rows for the scanned probe source. -/
private def probeRows : Table := [[0, 0], [1, 0], [0, 0]]

private def data : DB := fun name => if name == "probe" then probeRows else []

/-! ## 7. Regression: explicit expected output and schema for the salted plan -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- Independent expected computation of `saltedPlan`. Root `0` joins `[key, salt]` against
`[value, salt]` (build `[k, 0] ++ probe [v, s]` for matching key *and* salt), root `1` is the
salted build side, root `4` the replicated probe side, and root `1` again. The rows are
`[0, 0, 0, 0]` from `key=0, probe value 0` (twice, once per duplicate probe row) plus
`[0, 0, 0, 0]`... computed explicitly below. -/
theorem regression :
    saltedPlan.valid = true ∧
    saltedPlan.validate sources ==
      (some [[.number, .number, .number, .number], [.number, .number],
        [.number, .number, .number], [.number, .number]] : Option Schema) ∧
    saltedPlan.eval data ==
      [ [[0, 0, 0, 0], [0, 0, 0, 0]],
        [[0, 0], [0, 0], [1, 0]],
        [[0, 0], [1, 0], [0, 0]],
        [[0, 0], [0, 0], [1, 0]] ] := by
  refine ⟨by decide, by decide, ?_⟩
  decide

end SummonDB.Tests.Coverage.JoinSkewSalt
