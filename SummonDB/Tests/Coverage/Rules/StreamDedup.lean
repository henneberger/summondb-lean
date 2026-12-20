import SummonDB.Stream.Updates.Distinct
import SummonDB.Verification.Coverage

/-!
# `stream.dedup` — keep-first deduplication contract

-- GAP: the topic `stream.dedup` ("ROW_NUMBER() OVER (PARTITION BY k ORDER BY t) = 1" lowered to a
-- dedicated keep-first / keep-last deduplicate operator, insert-only for keep-first, upsert for
-- keep-last) has **no registered rewrite rule**: `DAG.standardRegistry.rules` does not contain the
-- id `stream.dedup`. `DAG.streamFamily` only registers `stream.filter-fuse`, `stream.calc-fuse`,
-- `stream.exchange-elide`, `stream.calc-trivial`, `stream.streamjoin-on-pushdown`,
-- `stream.left-join-redundant-outer-on-elim` plus the inequality / join-width / constant-anti
-- stream rules. So there is no rule to enable or disable and no optimizer plan or cost claim to
-- make; `Optimizer` is deliberately *not* used here.

This test pins down the real production primitive behind the topic: the append-only keep-first
deduplication step `SummonDB.Stream.dedupKeepFirst` (`seen batch ↦ (updatedSeen, newlyEmitted)`),
with its proved state invariant (prefix stability — the seen state grows only by the emitted rows,
so a keep-first stream never retracts) and its proved bag equivalence with `Table.eraseDups` on the
accumulated table. Expected tables are spelled out explicitly; the boundary rows (repeated keys,
literal duplicate rows, `NULL` keys, rows already present in `seen`, empty batch and empty state)
are exercised on both the positive and the negative side.
-/

namespace SummonDB.Tests.Coverage.StreamDedup
open SummonDB.Stream Verification

private def rA : Row := [.text "a", .num 1]
private def rB : Row := [.text "b", .num 2]
private def rA3 : Row := [.text "a", .num 3]
private def rN4 : Row := [.null, .num 4]
private def rN5 : Row := [.null, .num 5]

/-- Input batch: repeated key `a`, a duplicated literal row, and two `NULL`-keyed rows. -/
private def batch : Table := [rA, rB, rA3, rN4, rA3, rN5]

/-- First arrival order, one row per distinct row. -/
private def expected : Table := [rA, rB, rA3, rN4, rN5]

/-- Rows already materialized in the seen state (includes a mixed-cell row). -/
private def seen : Table := [rA, rB, [.null, .num 4], [.text "z", .num 0]]

/-- Second batch: two already-seen rows (one of them twice) and one genuinely new row. -/
private def batch2 : Table := [rA, [.null, .num 4], rA, rN5]

/-- Expected emission of `batch2` against `seen`: only the unseen row. -/
private def expected2 : Table := [rN5]

/-- The seen state after `batch2`, in order: old seen rows, then the newly emitted row. -/
private def state2 : Table := [rA, rB, [.null, .num 4], [.text "z", .num 0], rN5]

/-- Independent oracle for keep-first deduplication: `dedupKeepFirst` from an empty state is the
row-level `Table.eraseDups` of the batch. -/
private def oracle (t : Table) : Table := t.eraseDups

/-! ## Exact expected behaviour of the production step -/

-- Keep-first from an empty state: duplicates collapsed, first occurrence kept, arrival order held.
#guard (dedupKeepFirst [] batch).2 == expected
#guard (dedupKeepFirst [] batch).1 == expected
#guard expected != batch                      -- duplicates really are dropped (6 rows -> 5)
#guard (dedupKeepFirst [] batch).2.length == 5 ∧ batch.length == 6

-- Empty state and empty batch are the identity boundaries.
#guard (dedupKeepFirst [] []) == ([], [])
#guard dedupKeepFirst seen [] == (seen, [])
#guard (dedupKeepFirst [] batch).2 ≠ []      -- non-empty input does emit

-- Boundary: a batch of only already-seen rows emits nothing and leaves the state untouched.
#guard (dedupKeepFirst seen [rA, rA, [.null, .num 4]]).2 == []
#guard (dedupKeepFirst seen [rA, rA, [.null, .num 4]]).1 == seen

-- Boundary: an unseen row is emitted exactly once even when it repeats inside the batch.
#guard (dedupKeepFirst seen batch2).2 == expected2
#guard (dedupKeepFirst seen batch2).1 == state2

-- The `NULL`-keyed row `[.null, 4]` is not confused with `[.null, 5]`, and `NULL` rows are kept,
-- not dropped: they are just rows that happen to start with a `NULL` cell.
#guard (dedupKeepFirst [] [rN4, rN5]).2 == [rN4, rN5]
#guard (dedupKeepFirst [] [rN4, rN4]).2 == [rN4]
#guard rN4 ≠ rN5

-- Keep-first deduplicates whole rows, preserving first-arrival order: `[.text "a", 1]` and
-- `[.text "a", 3]` are distinct rows, so both are kept in input order.
#guard (dedupKeepFirst [] [rA, rA3]).2 == [rA, rA3]
#guard (dedupKeepFirst [] [rA3, rA]).2 == [rA3, rA]
#guard oracle batch == expected

-- Two consecutive steps agree with the oracle over the concatenation (statefulness).
#guard (dedupKeepFirst (dedupKeepFirst [] batch).1 batch2).1 == oracle (batch ++ batch2)
#guard (dedupKeepFirst (dedupKeepFirst [] batch).1 batch2).2 ==
  (oracle (batch ++ batch2)).drop (oracle batch).length

/-! ## The naive Top-N / ROW_NUMBER reading this replaces -/

-- A literal "keep first row per key" reading on the projected key `[.col 0]` would emit the same
-- rows on `batch`; the production operator instead deduplicates whole rows, so the two disagree on
-- rows that share a key but not the payload. That difference is stated explicitly, not assumed.
private def keys (t : Table) : Table := (t.map fun r => [r.headD .null]).eraseDups

#guard keys batch == [[.text "a"], [.text "b"], [.null]]
#guard (keys batch).length == 3 ∧ (dedupKeepFirst [] batch).2.length == 5

/-! ## Proved contract -/

/-- **Prefix stability** (`stream.dedup`, insert-only keep-first): the updated seen state is exactly
the old state followed by the emitted rows, so nothing already emitted is ever retracted. -/
theorem keepFirst_prefix_stable (s b : Table) :
    (dedupKeepFirst s b).1 = s ++ (dedupKeepFirst s b).2 :=
  dedupKeepFirst_prefix_stable s b

/-- **Bag equivalence** with `Table.eraseDups`: from a duplicate-free state, the updated state is a
permutation of the deduplicated accumulated table. -/
theorem keepFirst_bag_equiv {s : Table} (hnd : s.Nodup) (b : Table) :
    (dedupKeepFirst s b).1.Perm (s ++ b).eraseDups :=
  dedupKeepFirst_perm_eraseDups hnd b

/-- **Empty batch is a no-op** and **unseen rows are emitted once**: the concrete table claims above
are consequences of one proven statement about the production step. -/
theorem keepFirst_concrete :
    (dedupKeepFirst [] batch).1 = expected ∧
    (dedupKeepFirst [] batch).2 = expected ∧
    (dedupKeepFirst seen []).1 = seen ∧
    (dedupKeepFirst seen []).2 = [] ∧
    (dedupKeepFirst seen batch2).1 = state2 ∧
    (dedupKeepFirst seen batch2).2 = expected2 ∧
    oracle batch = expected := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- **Soundness of the state contract**: for every input, the seen state after the step equals the
old state concatenated with the emitted rows. This is the property that makes keep-first output
insert-only. -/
theorem keepFirst_state_law :
    ∀ (s b : Table), (dedupKeepFirst s b).1 = s ++ (dedupKeepFirst s b).2 :=
  dedupKeepFirst_prefix_stable

/-- **Independent regression**: explicit expected tables, near misses in both directions, and the
`Table.eraseDups` oracle, checked by evaluation, not by unfolding the definition. -/
theorem regression :
    (dedupKeepFirst [] batch).2 = expected ∧
    (dedupKeepFirst [] batch).2 ≠ batch ∧
    (dedupKeepFirst seen [rA, rA, [.null, .num 4]]).2 = [] ∧
    (dedupKeepFirst seen batch2).2 = expected2 ∧
    (dedupKeepFirst [] []).1 = [] ∧
    (dedupKeepFirst [] []).2 = [] ∧
    (dedupKeepFirst [] [rN4, rN5]).2 ≠ (dedupKeepFirst [] [rN4]).2 ∧
    oracle (batch ++ batch2) =
      (dedupKeepFirst (dedupKeepFirst [] batch).1 batch2).1 := by
  decide

end SummonDB.Tests.Coverage.StreamDedup
