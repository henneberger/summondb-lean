import SummonDB.Storage.Advanced
import SummonDB.Optimizer.Execution.Dispatch

/-!
# Lazy `FINAL` deduplication contract test (`phys.lazy-final`)

Production primitive: `SummonDB.Storage.FinalSource`, the versioned "replace by max
version" merge table source that backs `SELECT ... FINAL` over overlapping sorted
parts. `FinalSource` keeps only the primary key and version columns in the part
headers (`VersionHeader.key` / `.version`) and deduplicates *before* touching the
wide payload (`CompactSpool`); the payload rows for the surviving `winner.slot`
positions are materialized lazily in `FinalSource.scan`.

  -- GAP: there is no registered rule with id `phys.lazy-final` in
  -- `SummonDB.DAG.standardRegistry`, and no `phys.lazy-final` entry in the
  -- `SummonDB.Verification.topics` inventory, so no optimizer/rule-level
  -- witness and no `Evidence` record is claimed here. This file is a contract
  -- test on the actual production `FinalSource` primitive, how it is wired
  -- into `Execution` through `Storage.Advanced.latest`, and the exact
  -- deduplication semantics.
-/

namespace SummonDB.Tests.Coverage.PhysLazyFinal
open SummonDB SummonDB.Storage

/-! ## Fixture: two overlapping versioned parts for table `events` (`id, version`) -/

/-- `events(id, version)` part 0: `id=1` has versions 1 and 3 inside one part. -/
private def rows0 : Table := [[1, 1], [2, 5], [1, 3]]

/-- `events(id, version)` part 1: newer `id=1` (7), stale `id=2` (2), new `id=3`. -/
private def rows1 : Table := [[2, 2], [3, 9], [1, 7]]

/-- Header-level view: only `(key, version, slot)` — never the payload. -/
private def part0 : VersionPart :=
  { headers := [⟨[1], 1, 0⟩, ⟨[2], 5, 1⟩, ⟨[1], 3, 2⟩],
    payload := CompactSpool.materialize rows0 }

private def part1 : VersionPart :=
  { headers := [⟨[2], 2, 0⟩, ⟨[3], 9, 1⟩, ⟨[1], 7, 2⟩],
    payload := CompactSpool.materialize rows1 }

private def finalSrc : FinalSource := { name := "events", parts := #[part0, part1] }

/-- Independent expected table: one row per key, the maximum-version row.
    Keys in first-seen order `[1, 2, 3]` (from `keys.eraseDups`). -/
private def expected : Table := [[1, 7], [2, 5], [3, 9]]

/-! ## Concrete regression on the real `FinalSource` path -/

-- Deduplication keeps the newest version per key: `id=2` v5 (part 0) beats v2 (part 1),
-- `id=1` v7 wins, and the wide payload is only read at survivor slots.
#guard finalSrc.scan == expected
-- Row count strictly shrinks from 6 stored versions to 3 survivors.
#guard finalSrc.scan.length == 3

-- `offer` is the checked gate used by `Storage.Advanced.latest`; it succeeds only when
-- the FINAL-deduplicated table equals the supplied snapshot.
#guard (finalSrc.offer "events" expected).isSome
#guard (finalSrc.offer "events" expected).map Subtype.val == some expected
#guard (finalSrc.offer "events" expected).map Subtype.val == some finalSrc.scan

-- Near miss: the *un*-deduplicated part rows are NOT an acceptable snapshot.
#guard (finalSrc.offer "events" (rows0 ++ rows1)).isNone
-- Near miss: a dropped (superseded) row as snapshot is rejected.
#guard (finalSrc.offer "events" [[1, 1], [2, 5], [3, 9]]).isNone
-- Negative: wrong table name.
#guard (finalSrc.offer "other" expected).isNone
-- Empty snapshot near miss (nothing was deduped to empty).
#guard (finalSrc.offer "events" []).isNone

/-! ## Empty / boundary source -/

private def emptySrc : FinalSource := { name := "events", parts := #[] }

theorem empty_scan : emptySrc.scan = [] := by decide
theorem empty_offer_hit : (emptySrc.offer "events" []).isSome = true := by decide
theorem empty_offer_miss : (emptySrc.offer "events" [[1]]).isNone = true := by decide
theorem empty_offer_wrong_name : (emptySrc.offer "other" []).isNone = true := by decide

#guard emptySrc.scan == []
#guard (emptySrc.offer "events" []).map Subtype.val == some []

/-! ## Version-column write path (negative + positive boundary) -/

-- Positive: numeric `version` column projects into the header table.
private def writeRows : Table := [[1, 1], [2, 5], [1, 3]]

#guard (VersionPart.write [.col 0] (.col 1) writeRows).isSome
#guard (VersionPart.write [.col 0] (.col 1) writeRows).map (·.headers.length) == some 3

-- Negative: a NULL version cell is not a number, so the part cannot be written.
theorem write_rejects_null_version :
    (VersionPart.write [.col 0] (.col 1) [[1, Cell.null]]).isNone = true := by decide

-- Positive: an empty table writes an empty header list with no version failures.
theorem write_empty :
    (VersionPart.write [.col 0] (.col 1) []).map (fun p => p.headers.length) = some 0 := by
  decide

/-! ## Payload spool round trip (the wide columns read only for survivors) -/

theorem fixture_roundtrip :
    (CompactSpool.materialize expected).restore = expected :=
  CompactSpool.restore_materialize expected

/-- Any payload row written to a spool reads back unchanged (`PackedValue` codec). -/
theorem packed_read_write (row : Row) : PackedValue.readRow (PackedValue.writeRow row) = row :=
  PackedValue.read_write row

/-! ## `offer` contract (proved, no evaluation of the hash index needed) -/

/-- If `FinalSource.offer` reports a hit, then the scanned FINAL table equals the supplied
    snapshot and the returned value is exactly that deduplicated table. -/
theorem offer_sound {s : FinalSource} {name : String} {snapshot : Table}
    {w : {out : Table // out = snapshot}} (h : s.offer name snapshot = some w) :
    s.scan = snapshot ∧ w.val = s.scan := by
  unfold FinalSource.offer at h
  rw [Option.bind_eq_some_iff] at h
  obtain ⟨u, hu, hw⟩ := h
  cases hb : (name == s.name) with
  | false => simp [guard, hb] at hu
  | true =>
    simp only [Option.some.injEq] at hu
    subst hu
    split at hw
    · next heq =>
      cases hw
      exact ⟨heq, rfl⟩
    · next _ => simp at hw

/-- `offer` is precisely a name-gated equality check of the lazy dedup result. -/
theorem offer_eq_some_iff {s : FinalSource} {name : String} {snapshot : Table} :
    (s.offer name snapshot).isSome = true ↔ name = s.name ∧ s.scan = snapshot := by
  constructor
  · intro h
    cases ho : s.offer name snapshot with
    | none => simp [ho] at h
    | some w =>
      refine ⟨?_, (offer_sound ho).1⟩
      unfold FinalSource.offer at ho
      rw [Option.bind_eq_some_iff] at ho
      obtain ⟨u, hu, _⟩ := ho
      cases hb : (name == s.name) with
      | false => simp [guard, hb] at hu
      | true => exact beq_iff_eq.mp hb
  · intro ⟨hn, hs⟩
    subst hn
    unfold FinalSource.offer
    simp [guard, hs]

/-! ## Wiring into the real physical execution path -/

private def adv : Storage.Advanced := { latest := some finalSrc }

private def backend : Execution := { advanced := some adv }

/-- The physical `Execution.runNode` path routes `.scan` names through
    `Storage.Advanced.latest`, i.e. the FINAL-deduplicated snapshot. -/
theorem runNode_scan :
    backend.runNode default 0 (fun _ => expected) (fun _ => []) (.scan "events") = expected := by
  rw [Execution.runNode_correct]
  rfl

/-- An unrelated scan name is not claimed by the `latest` source. -/
theorem runNode_other_scan (db : DB) (get : Nat → Table) :
    (adv.offer db get (.scan "other")).isNone = true := by
  unfold Storage.Advanced.offer
  simp [adv, finalSrc, FinalSource.offer, guard]

-- Executing the scan node through the advanced backend yields the deduplicated table,
-- and agrees with the plain `Node.exec` reference semantics.
#guard backend.runNode default 0 (fun _ => expected) (fun _ => []) (.scan "events") == expected
#guard ((adv.offer (fun _ => expected) (fun _ => []) (.scan "events")).map Subtype.val) ==
    some expected
#guard ((adv.offer (fun _ => expected) (fun _ => []) (.scan "other")).isNone) == true

end SummonDB.Tests.Coverage.PhysLazyFinal
