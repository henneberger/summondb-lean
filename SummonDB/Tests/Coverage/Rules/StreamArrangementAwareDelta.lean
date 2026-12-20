import SummonDB.Stream.Updates.Arrangement
import SummonDB.Verification.Coverage

/-! # `stream.arrangement-aware-delta` — shared `Arrangement` contract

## What production actually provides

`stream.arrangement-aware-delta` is **not** a registered DAG rewrite rule for this topic: the
identifier occurs only as the topic label on the shared keyed
`SummonDB.Stream.Arrangement` block (`SummonDB/Stream/Updates/Arrangement.lean`, "Shared
Arrangements" / "Shared Keyed Arrangement"). The real production primitive is `Arrangement`
itself: a reusable keyed index over a committed `Snapshot`, maintained incrementally by
`Arrangement.apply` and probed by `Arrangement.lookupTable` /
`Arrangement.lookupSnapshot`.

`Arrangement.lookupTable_perm` (production) proves that probing a maintained arrangement for a
key `k` is bag-equivalent to filtering the authoritative snapshot table by the projected key;
`Arrangement.shared_consumers_sound` extends that to two consumers probing distinct keys after one
incremental update — the "reusable index shared by several downstream consumers" contract,
without maintaining a separate binary intermediate.

## -- GAP: cost model / strategy selection is unimplemented

Production contains no rule, cost model or optimizer entry that *chooses* between arrangement
based delta joins and a maintained binary intermediate, no three-way delta-join path enumeration
over starting inputs ("count the missing indexes for every possible starting input"), no
timestamp coordination and no exactly-once emission of result changes. Those parts of the topic are
unimplemented, so this file emits **no** `Evidence` entry, asserts no optimizer cost comparison,
and claims no rewrite. It pins down the implemented contract only.
-/

namespace SummonDB.Tests.Coverage.StreamArrangementAwareDelta
open SummonDB.Stream

/-! ## Fixtures -/

/-- Two-column rows `[key, payload]` with an explicit SQL `NULL` key and duplicate rows. -/
private def baseTable : Table :=
  [[1, 10], [1, 10], [1, 20], [4, 40], [.null, 0]]

/-- `NULL` keys, duplicate keys, and a zero-weight entry. -/
private def noisyDelta : Delta :=
  [⟨[1, 10], 1⟩, ⟨[1, 10], 1⟩, ⟨[7, 70], 0⟩, ⟨[.null, 0], 1⟩, ⟨[4, 40], -1⟩]

/-- Inserts two new key groups (one with multiplicity 2). -/
private def growDelta : Delta := [⟨[7, 70], 2⟩, ⟨[9, 90], 1⟩]

/-- Retracts a row that is not present (underflow). -/
private def underflowDelta : Delta := [⟨[99, 990], -1⟩]

/-- Keys are the first column. -/
private def key1 : List Expr := [.col 0]

private def arr0 : Arrangement := Arrangement.init key1 (Snapshot.ofTable baseTable)

private def emptyArr : Arrangement := Arrangement.init key1 (Snapshot.ofTable [])

private def sources : Schemas := fun _ => some [.number, .number]

private def db : DB := fun name => if name == "items" then baseTable else []

/-! ## Positive contract: exact probe answers, duplicates, NULL and empty data -/

/-- Index construction and every probe boundary of the base arrangement: a duplicate key, a
single-row key, an absent key, a `NULL` key, and the empty index. -/
theorem probe_boundaries :
    arr0.lookupTable [1] = [[1, 10], [1, 10], [1, 20]] ∧
    arr0.lookupTable [4] = [[4, 40]] ∧
    arr0.lookupTable [7] = [] ∧
    arr0.lookupTable [.null] = [[.null, 0]] ∧
    (arr0.lookupTable [1]).length = 3 ∧
    emptyArr.lookupTable [1] = [] ∧
    emptyArr.lookupTable [.null] = [] := by decide

/-- Incremental maintenance: the arrangement after a mixed delta exposes exactly the rows whose
multiplicity survived the update, and the retracted key becomes empty while the doubled `NULL`
key doubles. Duplicate client entries in one batch consolidate. -/
theorem incremental_probe :
    (arr0.apply noisyDelta).lookupTable [1, 10] = [[1, 10], [1, 10], [1, 10], [1, 10]] ∧
    (arr0.apply noisyDelta).lookupTable [1, 20] = [[1, 20]] ∧
    (arr0.apply noisyDelta).lookupTable [4, 40] = [] ∧
    (arr0.apply noisyDelta).lookupTable [.null, 0] = [[.null, 0], [.null, 0]] ∧
    (arr0.apply noisyDelta).lookupTable [7, 70] = [] ∧
    (arr0.apply growDelta).lookupTable [7, 70] = [[7, 70], [7, 70]] ∧
    (arr0.apply growDelta).lookupTable [9, 90] = [[9, 90]] ∧
    (arr0.apply growDelta).lookupTable [.null, 0] = [[.null, 0]] ∧
    (arr0.apply []).lookupTable [1] = [[1, 10], [1, 10], [1, 20]] := by decide

/-- A probe after maintenance agrees with filtering the *updated* snapshot table, and the
incrementally maintained index answers exactly like a fresh index rebuilt from the updated state. -/
theorem incremental_probe_matches_snapshot :
    (arr0.apply noisyDelta).lookupTable [1] =
      ((arr0.apply noisyDelta).state.toTable.filter
        fun c => SummonDB.project key1 c == [1]) ∧
    (arr0.apply noisyDelta).lookupTable [.null] =
      ((arr0.apply noisyDelta).state.toTable.filter
        fun c => SummonDB.project key1 c == [.null]) ∧
    (arr0.apply noisyDelta).lookupTable [1] =
      (Arrangement.init key1 (arr0.apply noisyDelta).state).lookupTable [1] := by decide

/-! ## Soundness (all-database statement, from production theorems) -/

/-- Initializing from a valid snapshot yields a valid arrangement. -/
theorem init_valid (s : Snapshot) (hs : s.Valid) : (Arrangement.init key1 s).Valid :=
  Arrangement.valid_init key1 hs

/-- Incremental maintenance preserves validity whenever the delta is applicable. -/
theorem apply_preserves_valid {arr : Arrangement} {d : Delta}
    (hd : d.Applicable arr.state) : (arr.apply d).Valid :=
  Arrangement.apply_valid hd

/-- **Core contract**: for every valid arrangement and every probe key `k`, the maintained index
returns exactly the rows of the snapshot table whose projected key equals `k` — as a bag, so
duplicates and `NULL` keys are preserved. -/
theorem lookup_agrees_with_snapshot {arr : Arrangement} (h : arr.Valid) (k : Row) :
    (arr.lookupTable k).Perm
      (arr.state.toTable.filter fun c => SummonDB.project arr.keyExprs c == k) :=
  Arrangement.lookupTable_perm h k

/-- Two downstream consumers sharing one arrangement after a simultaneous update both observe
exact bag agreement with the updated snapshot, at distinct probe keys. -/
theorem shared_consumers {arr : Arrangement} {d : Delta} (hd : d.Applicable arr.state)
    (k₁ k₂ : Row) :
    ((arr.apply d).lookupTable k₁).Perm
      ((arr.state.apply d).toTable.filter fun c => SummonDB.project arr.keyExprs c == k₁) ∧
    ((arr.apply d).lookupTable k₂).Perm
      ((arr.state.apply d).toTable.filter fun c => SummonDB.project arr.keyExprs c == k₂) :=
  Arrangement.shared_consumers_sound hd k₁ k₂

/-! ## Validity guards, duplicates and negative boundaries -/

/-- Applicable deltas (including the empty delta and a delta touching `NULL` keys twice) keep
the arrangement valid, so probes stay well defined. -/
#guard (arr0.apply noisyDelta).Valid
#guard (arr0.apply noisyDelta).state.validBool
#guard (arr0.apply growDelta).Valid
#guard (arr0.apply []).Valid
#guard emptyArr.Valid
#guard Delta.canonicalBool (arr0.apply noisyDelta).state.entries

/-- Negative boundary: retracting an absent row is *not* applicable — `applicableBool` rejects it
and applying it would give the row a negative multiplicity, exactly the situation the snapshot
invariant guards against for a reusable index. -/
#guard !(underflowDelta.applicableBool arr0.state)
#guard underflowDelta.applicableBool (arr0.state.apply growDelta)
#guard (arr0.state.apply growDelta).weight [99, 990] == 0
#guard (arr0.state.apply underflowDelta).weight [99, 990] == -1
#guard !(arr0.state.apply underflowDelta).validBool

/-- Multiplicities after maintenance, including the zero-weight entry that contributes nothing
and the retracted row that disappears entirely. -/
#guard (arr0.apply noisyDelta).weight [1, 10] == 4
#guard (arr0.apply noisyDelta).weight [4, 40] == 0
#guard (arr0.apply noisyDelta).weight [.null, 0] == 2
#guard (arr0.apply noisyDelta).weight [7, 70] == 0
#guard (arr0.apply growDelta).weight [7, 70] == 2

/-- Three consumers share one maintained arrangement and probe distinct keys (including a key
retracted to weight zero and a `NULL` key). -/
#guard Id.run do
  let a := arr0.apply noisyDelta
  let c1 := a.lookupTable [1, 10]
  let c2 := a.lookupTable [.null]
  let c3 := a.lookupTable [4, 40]
  let c4 := a.lookupTable [99, 990]
  return c1.length == 4 && c2.length == 2 && c3.isEmpty && c4.isEmpty

/-- The reusable index survives maintenance: probing before and after an identity (zero-weight)
update returns the same answer, while a real update changes it. -/
#guard (arr0.apply [⟨[7, 70], 0⟩]).lookupTable [1] == arr0.lookupTable [1]
#guard (arr0.apply noisyDelta).lookupTable [1] != arr0.lookupTable [1]

/-- The arrangement state materializes through the same `DBSnapshot`/DB bridge used by the
streaming tests, and the scan relation it indexes is the one supplied. -/
#guard (Snapshot.ofTable (db "items")).toTable.Perm baseTable
#guard (arr0.state.toTable.filter fun c => SummonDB.project key1 c == [4]).length == 1
#guard (arr0.state.toTable.filter fun c => SummonDB.project key1 c == [.null]).length == 1
#guard (arr0.state.toTable.filter fun c => SummonDB.project key1 c == [7]).length == 0

/-! ## Registration reality check (no rewrite claimed) -/

/-- `stream.arrangement-aware-delta` names no registered rule: the identifier is absent from the
standard registry, unlike a genuinely registered stream rule. Registration is therefore never
claimed in this file. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem notRegistered :
    ("stream.arrangement-aware-delta" ∈ standardRegistry.rules.map (·.id)) = false ∧
    ("stream.join-state-prune" ∈ standardRegistry.rules.map (·.id)) = true := by
  decide

end SummonDB.Tests.Coverage.StreamArrangementAwareDelta
