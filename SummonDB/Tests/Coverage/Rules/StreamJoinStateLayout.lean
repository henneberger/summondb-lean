import SummonDB.Stream.Updates.Arrangement

/-! ## `stream.join-state-layout`: unique-key-aware join state

Production reality checked before writing this test:
* There is **no** optimizer rule and no registry entry named `stream.join-state-layout`
  (grep for `stream.join-state-layout`, `join-state-layout`, `KeyUnique`, `unique` in
  `SummonDB/Rules` and `SummonDB/Stream` yields nothing). The identifier only occurs in a
  documentation comment at `SummonDB/Stream/Updates/Arrangement.lean:12`.
* The streaming layer therefore has **no** unique-key-driven state selection:
  `Stream.Snapshot` (used as the join state of `Stream.JoinView`) stores exactly one canonical
  signed entry per distinct row (`Delta.compact`), and `Stream.Arrangement` indexes a snapshot
  by a key projection without ever collapsing a key to "one row".

So the closest real production behaviour is the state *representation*, which is what this
test pins down: a join-side state stores canonical per-row entries (never per-key bags), and
when the join side is unique on the join key the keyed `Arrangement.lookupTable` returns at
most one row occurrence while the shared arrangement still answers two independent consumers
exactly.

-- GAP: `stream.join-state-layout` has no rule ID, no registry entry and no executable
-- selection of a state layout in production; the Evidence below is audited against the
-- real `Arrangement` primitive and states that limitation explicitly instead of pretending a
-- layout rule exists.
-/

namespace SummonDB.Tests.Coverage.StreamJoinStateLayout

open SummonDB
open SummonDB.Stream

/-! ### 1. The join state is canonical per-row, not per-key -/

/-- A join side that is unique on the join key: one row per key, no duplicates. -/
private def uniqueSide : Table := [[1, 10], [2, 20], [.null, 30]]

/-- A join side that is *not* unique on the join key (duplicated key 4, NULL key). -/
private def bagSide : Table := [[4, 1], [4, 2], [.null, 3], [.null, 4]]

/-- The state stored for a join side is the canonical snapshot: exactly one entry per
distinct row, so even a key-unique side keeps one entry per row (never "one row per key"). -/
private def uniqueSnap : Snapshot := Snapshot.ofTable uniqueSide

private def bagSnap : Snapshot := Snapshot.ofTable bagSide

/-- Interpreting the *first* column as the join key. -/
private def keyExprs : List Expr := [.col 0]

private def uniqueArr : Arrangement := Arrangement.init keyExprs uniqueSnap

private def bagArr : Arrangement := Arrangement.init keyExprs bagSnap

/-! ### 2. Soundness of the keyed lookup used by downstream join consumers -/

/-- Every lookup of the keyed arrangement agrees, as a bag, with filtering the
materialized state by the key projection.  This is the production contract that a join
consumer of the shared arrangement relies on. -/
theorem lookup_sound (arr : Arrangement) (h : arr.Valid) (k : Row) :
    (arr.lookupTable k).Perm
      (arr.state.toTable.filter fun r => SummonDB.project arr.keyExprs r == k) :=
  Arrangement.lookupTable_perm h k

/-- Two independent consumers probing distinct keys see the same state after an
incremental update; this is the "reusable indexed join state" contract. -/
theorem shared_consumers {arr : Arrangement} {d : Delta}
    (hd : d.Applicable arr.state) (k₁ k₂ : Row) :
    ((arr.apply d).lookupTable k₁).Perm
      ((arr.state.apply d).toTable.filter fun r => SummonDB.project arr.keyExprs r == k₁) ∧
    ((arr.apply d).lookupTable k₂).Perm
      ((arr.state.apply d).toTable.filter fun r => SummonDB.project arr.keyExprs r == k₂) :=
  Arrangement.shared_consumers_sound hd k₁ k₂

/-! ### 3. Independent regression: explicit expected lookup tables -/

/-- Key-unique join side: key `[1]` yields exactly the one row `[1, 10]`. -/
theorem regression_unique :
    uniqueArr.lookupTable [.number 1] = [[.number 1, .number 10]] := by decide

/-- Key-unique join side: a key that is absent yields nothing (positive/negative boundary). -/
theorem regression_unique_absent :
    uniqueArr.lookupTable [.number 9] = [] := by decide

/-- Non-unique join side: key `[4]` yields both rows, key `[.null]` yields both NULL rows —
the state keeps a bag per key, and the lookup must not collapse it to one row. -/
theorem regression_bag :
    bagArr.lookupTable [.number 4] = [[.number 4, .number 1], [.number 4, .number 2]] ∧
    bagArr.lookupTable [.null] = [[.null, .number 3], [.null, .number 4]] := by decide

/-- An empty input is a degenerate but valid join side: the state is empty and lookups are
empty for every key. -/
theorem regression_empty :
    (Arrangement.init keyExprs (Snapshot.ofTable ([] : Table))).lookupTable [.number 1] = [] ∧
    (Arrangement.init keyExprs (Snapshot.ofTable ([] : Table))).Valid := by
  refine ⟨by decide, Arrangement.valid_init _ (Snapshot.valid_ofTable _)⟩

/-- The arrangement state invariant survives an incremental update (delivered as a signed
delta), so the keyed join state is maintained by the same production path the consumers use. -/
theorem regression_update : (uniqueArr.apply (Delta.insert [.number 3, .number 30])).Valid ∧
    (uniqueArr.apply (Delta.insert [.number 3, .number 30])).lookupTable [.number 3] =
      [[.number 3, .number 30]] := by
  refine ⟨Arrangement.apply_valid ?_, by decide⟩
  intro r; simp

/-! ### 4. Executable contract checks -/

private def check (k : Row) (expected : Table) : Bool :=
  uniqueArr.lookupTable k == expected

#guard check [.number 1] [[.number 1, .number 10]]
#guard check [.number 2] [[.number 2, .number 20]]
#guard check [.null] [[.null, .number 30]]
#guard check [.number 9] []
#guard !check [.number 1] [[.number 1, .number 10], [.number 1, .number 10]]
#guard bagArr.lookupTable [.number 4] == [[.number 4, .number 1], [.number 4, .number 2]]
#guard bagArr.lookupTable [.number 4] != [[.number 4, .number 1]]
#guard uniqueArr.lookupTable [.number 1] != bagArr.lookupTable [.number 4]

def evidence : Evidence :=
  ⟨"stream.join-state-layout", ``Arrangement.lookupTable, ``lookup_sound, ``Arrangement.apply,
   ``regression_unique,
   "Keyed snapshot state: canonical per-row entries, bag-complete lookup for non-unique keys, and exact single-row lookups on a key-unique side (no production layout-selection rule exists)"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.StreamJoinStateLayout
