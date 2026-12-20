import SummonDB.Stream.Updates.Snapshot
import SummonDB.Stream.Updates.Join
import SummonDB.Semantics.Joins

/-!
# `stream.anti-join-zero-count` — contract test

-- GAP: there is no registered production rule with id `stream.anti-join-zero-count`
-- (nor any theorem named `notExists_eq_zeroCount_leftJoin`). The id appears only in
-- documentary comments in `SummonDB/Stream/Updates/Join.lean`; the rules that actually
-- implement anti-join lowering in the registry are `stream.const-anti-join-count` /
-- `join.*` in `SummonDB/Rules/Stream/ConstantAnti.lean`.
--
-- The closest REAL production primitive for the documented lowering
-- ("NOT EXISTS == keyed COUNT(*) + LEFT JOIN ... WHERE COALESCE(__cnt,0)=0",
-- coalescing child insert/delete churn into `0 <-> >0` transitions) is the keyed
-- match-count anti-join of `SummonDB/Stream/Updates/Join.lean`:
--   `Snapshot.matchCount`, `Snapshot.antiJoin`, `Snapshot.semiJoin`,
-- and, on the batch side, `joinRows .anti` in `SummonDB/Semantics/Joins.lean`.
-- The tests below are therefore stated directly against those declarations, with no
-- fake optimizer wrapper and no Evidence entry (the topic scope is unsupported).
-/

namespace SummonDB.Tests.Coverage.StreamAntiJoinZeroCount

open SummonDB
open SummonDB.Stream
open SummonDB.Stream.Snapshot

/-! ## The anti-join predicate used throughout: `left.id = right.tenant_id` -/

/-- Anti-join / correlation predicate `col 0 = col 1` over the concatenated row `a ++ b`. -/
private def eqKey : Pred := .eq (.col 0) (.col 1)

/-! ## Explicit expected data (NULLs, duplicates, empty partitions) -/

/-- Left side (`tenants`) with a NULL key and a duplicated key. -/
private def tenants : Table := [[1], [.null], [4], [4], [7]]

/-- Right side (`orders`) with a NULL, duplicates and a payload column so matching
under `eqKey` is visible in the concatenated row. -/
private def orders : Table := [[4, 10], [.null, 20], [4, 30], [9, 40]]

private def ordersEmpty : Table := []

private def sLeft : Snapshot := Snapshot.ofTable tenants
private def sRight : Snapshot := Snapshot.ofTable orders
private def sRightEmpty : Snapshot := Snapshot.ofTable ordersEmpty

/-- Independent expected `matchCount` values for the left keys:
`1 -> 0`, `[.null] -> 0` (NULL never matches), `4 -> 2` (duplicates counted),
`7 -> 0`. -/
private def expectedCounts : List Int := [0, 0, 2, 0]

/-- Independent expected batch anti-join result: only keys with zero matches survive. -/
private def expectedAnti : Table := [[1], [.null], [7]]

/-- Independent expected batch semi-join result: keys with at least one match. -/
private def expectedSemi : Table := [[4], [4]]

/-! ## Production theorem: `matchCount` is exactly the snapshot-filter length -/

theorem counts_exact :
    matchCount eqKey [1] sRight = 0 ∧
    matchCount eqKey [.null] sRight = 0 ∧
    matchCount eqKey [4] sRight = 2 ∧
    matchCount eqKey [7] sRight = 0 ∧
    expectedCounts = [matchCount eqKey [1] sRight, matchCount eqKey [.null] sRight,
      matchCount eqKey [4] sRight, matchCount eqKey [7] sRight] := by
  decide

#guard [matchCount eqKey [1] sRight, matchCount eqKey [.null] sRight,
        matchCount eqKey [4] sRight, matchCount eqKey [7] sRight] == expectedCounts

/-- Exact production characterisation: `matchCount = 0` iff no right row matches. -/
theorem zero_count_iff_no_match :
    (matchCount eqKey [1] sRight = 0 ↔
        (sRight.toTable.filter fun b => test eqKey ([1] ++ b)).isEmpty = true) ∧
    (matchCount eqKey [4] sRight = 0 ↔
        (sRight.toTable.filter fun b => test eqKey ([4] ++ b)).isEmpty = true) :=
  ⟨matchCount_eq_zero_iff eqKey [1] (Snapshot.valid_ofTable orders),
   matchCount_eq_zero_iff eqKey [4] (Snapshot.valid_ofTable orders)⟩

/-- Positive-count boundary: `0 < matchCount` iff at least one right row matches. -/
theorem pos_count_iff_match :
    0 < matchCount eqKey [4] sRight ∧
    ¬ (0 < matchCount eqKey [7] sRight) := by decide

#guard 0 < matchCount eqKey [4] sRight && !(0 < matchCount eqKey [7] sRight)

/-! ## Anti-join / semi-join on committed snapshots -/

/-- Keyed anti-join keeps exactly the rows with `matchCount = 0`, and preserves
multiplicity of duplicated left rows (`[4]` twice is dropped twice). -/
theorem antiJoin_zero_count :
    (Snapshot.antiJoin eqKey sLeft sRight).toTable.Perm expectedAnti ∧
    (Snapshot.antiJoin eqKey sLeft sRight).weight [4] = 0 ∧
    (Snapshot.antiJoin eqKey sLeft sRight).weight [1] = 1 ∧
    (Snapshot.antiJoin eqKey sLeft sRight).weight [.null] = 1 := by
  decide

#guard (Snapshot.antiJoin eqKey sLeft sRight).toTable.length == expectedAnti.length &&
       expectedAnti.all (fun r => (Snapshot.antiJoin eqKey sLeft sRight).toTable.count r == expectedAnti.count r)

/-- Semi-join is the complementary filter: it keeps the rows with `0 < matchCount`. -/
theorem semiJoin_pos_count :
    (Snapshot.semiJoin eqKey sLeft sRight).toTable.Perm expectedSemi ∧
    (Snapshot.semiJoin eqKey sLeft sRight).weight [4] = 2 := by
  decide

#guard (Snapshot.semiJoin eqKey sLeft sRight).toTable == expectedSemi

/-- The two are complementary on a valid snapshot: every left row is emitted by
exactly one of the anti/semi filters. -/
theorem anti_semi_complement :
    (Snapshot.antiJoin eqKey sLeft sRight).totalWeight +
      (Snapshot.semiJoin eqKey sLeft sRight).totalWeight = sLeft.totalWeight := by
  decide

#guard (Snapshot.antiJoin eqKey sLeft sRight).totalWeight +
         (Snapshot.semiJoin eqKey sLeft sRight).totalWeight == sLeft.totalWeight

/-! ## The documented "LEFT JOIN ... WHERE COALESCE(__cnt,0)=0" form, computed directly -/

/-- The keyed `COUNT(*)` aggregate of the right side, materialized as `(key, __cnt)`
pairs with `__cnt` a raw `Nat` (`0`/`>0` is all the anti-join needs). -/
private def keyedCount (t : Table) : List (Cell × Nat) :=
  t.foldl (fun acc r =>
    let k := Row.atCol r 0
    if k == .null then acc else
    match acc.find? (fun (k', _) => k' == k) with
    | some _ => acc.map (fun (k', c) => if k' == k then (k', c + 1) else (k', c))
    | none => acc ++ [(k, 1)]) []

/-- `COALESCE(__cnt, 0) = 0` on the LEFT JOIN: emulate it by looking the group up and
treating a missing group as `0`. -/
private def leftJoinZeroCount (l r : Table) : Table :=
  l.filter fun a =>
    let k := Row.atCol a 0
    match (keyedCount r).find? (fun (k', _) => k' == k) with
    | some (_, c) => c == 0
    | none => true

/-- The aggregate is exactly `matchCount` when the group key is the left key. -/
theorem zeroCount_leftJoin_eq_antiJoin :
    (leftJoinZeroCount tenants orders).isEmpty = false ∧
    (leftJoinZeroCount tenants orders).length =
      (Snapshot.antiJoin eqKey sLeft sRight).toTable.length ∧
    (Snapshot.antiJoin eqKey sLeft sRight).toTable.count [4] =
      (leftJoinZeroCount tenants orders).count [4] := by
  decide

#guard leftJoinZeroCount tenants orders == expectedAnti &&
       (Snapshot.antiJoin eqKey sLeft sRight).toTable.length == expectedAnti.length &&
       expectedAnti.all (fun r => (Snapshot.antiJoin eqKey sLeft sRight).toTable.count r == expectedAnti.count r)

/-- The zero-count left join is bag-equal to the batch `joinRows .anti`. -/
theorem zeroCount_leftJoin_perm_joinRows :
    (leftJoinZeroCount tenants orders).Perm (joinRows .anti eqKey tenants orders) ∧
    (leftJoinZeroCount tenants orders).Perm expectedAnti := by
  decide

#guard joinRows .anti eqKey tenants orders == expectedAnti

/-! ## Negative boundary: empty right side - every left row is unmatched -/

theorem empty_right_all_unmatched :
    (Snapshot.antiJoin eqKey sLeft sRightEmpty).toTable.Perm tenants ∧
    (Snapshot.semiJoin eqKey sLeft sRightEmpty).totalWeight = 0 ∧
    matchCount eqKey [4] sRightEmpty = 0 := by
  decide

#guard (Snapshot.antiJoin eqKey sLeft sRightEmpty).toTable.length == tenants.length &&
       tenants.all (fun r => (Snapshot.antiJoin eqKey sLeft sRightEmpty).toTable.count r == tenants.count r) &&
       (Snapshot.semiJoin eqKey sLeft sRightEmpty).totalWeight == 0 &&
       matchCount eqKey [4] sRightEmpty == 0

/-! ## CDC churn: insert / delete coalesces into `0 <-> >0` transitions -/

/-- A batch of signed right-side updates: insert `[4,10]`, insert `[4,10]` again,
delete `[4,10]`, then insert `[5,50]`; plus a delete of a never-inserted key. -/
private def churn : Delta :=
  [Change.insert [4, 10], Change.insert [4, 10], Change.delete [4, 10],
   Change.insert [5, 50], Change.delete [8, 80]]

/-- Count at the start (initial right side has two `[4,*]` matches: 2 already > 0). -/
private def countStart : Int := matchCount eqKey [4] sRight

/-- Apply the churn delta and recompute the count: `2 + (1 + 1 - 1) = 3`, the
insert/delete pair coalesces into a single `>0` state rather than emitting at every step. -/
theorem churn_coalesces :
    matchCount eqKey [4] (sRight.apply churn) = countStart + deltaMatchCount eqKey [4] churn ∧
    deltaMatchCount eqKey [4] churn = 1 ∧
    countStart = 2 ∧
    matchCount eqKey [4] (sRight.apply churn) = 3 ∧
    matchCount eqKey [8] (sRight.apply churn) = -1 := by
  decide

#guard matchCount eqKey [4] (sRight.apply churn) == 3 &&
       deltaMatchCount eqKey [4] churn == 1 &&
       matchCount eqKey [8] (sRight.apply churn) == -1

/-- Exact incremental law (production theorem) applied to the churn batch. -/
theorem churn_incremental :
    matchCount eqKey [4] (sRight.apply churn) =
      matchCount eqKey [4] sRight + deltaMatchCount eqKey [4] churn ∧
    matchCount eqKey [8] (sRight.apply churn) =
      matchCount eqKey [8] sRight + deltaMatchCount eqKey [8] churn :=
  ⟨matchCount_apply eqKey [4] sRight churn, matchCount_apply eqKey [8] sRight churn⟩

/-- A `0 -> >0` transition flips the anti-join membership of the left key `[6]`:
before the insert it is emitted, after the insert it is not. -/
theorem zero_to_pos_transition :
    matchCount eqKey [6] sRight = 0 ∧
    matchCount eqKey [6] (sRight.apply (Delta.insert [6, 60])) = 1 ∧
    (Snapshot.antiJoin eqKey (Snapshot.ofTable [[6]]) sRight).weight [6] = 1 ∧
    (Snapshot.antiJoin eqKey (Snapshot.ofTable [[6]]) (sRight.apply (Delta.insert [6, 60]))).weight
      [6] = 0 := by
  decide

#guard matchCount eqKey [6] sRight == 0 &&
       matchCount eqKey [6] (sRight.apply (Delta.insert [6, 60])) == 1 &&
       (Snapshot.antiJoin eqKey (Snapshot.ofTable [[6]]) sRight).toTable == [[6]] &&
       (Snapshot.antiJoin eqKey (Snapshot.ofTable [[6]])
          (sRight.apply (Delta.insert [6, 60]))).toTable == []

/-- A `>0 -> 0` transition over the retraction of an insert: emit on the return to zero. -/
theorem pos_to_zero_transition :
    let ins : Delta := Delta.insert [6, 60]
    let d := Delta.diffTable ((sRight.apply ins).toTable) sRight.toTable
    matchCount eqKey [6] ((sRight.apply ins).apply d) = 0 ∧
    (Snapshot.antiJoin eqKey (Snapshot.ofTable [[6]]) ((sRight.apply ins).apply d)).weight [6] =
      1 := by
  decide

#guard let ins : Delta := Delta.insert [6, 60]
       let d := Delta.diffTable ((sRight.apply ins).toTable) sRight.toTable
       matchCount eqKey [6] ((sRight.apply ins).apply d) == 0 &&
       (Snapshot.antiJoin eqKey (Snapshot.ofTable [[6]])
          ((sRight.apply ins).apply d)).toTable == [[6]]

/-! ## The anti-join as the `COALESCE(__cnt,0)=0` left join is exact for the whole bag -/

/-- On the empty right side the zero-count left join agrees with `joinRows .anti` and
keeps a duplicated left key twice. -/
theorem empty_right_zero_count_leftJoin :
    (leftJoinZeroCount tenants ordersEmpty).Perm tenants ∧
    (leftJoinZeroCount tenants ordersEmpty).Perm
      (joinRows .anti eqKey tenants ordersEmpty) ∧
    (leftJoinZeroCount tenants ordersEmpty).count [4] = 2 := by
  decide

#guard leftJoinZeroCount tenants ordersEmpty == tenants &&
       leftJoinZeroCount tenants ordersEmpty == joinRows .anti eqKey tenants ordersEmpty &&
       (leftJoinZeroCount tenants ordersEmpty).count [4] == 2

end SummonDB.Tests.Coverage.StreamAntiJoinZeroCount
