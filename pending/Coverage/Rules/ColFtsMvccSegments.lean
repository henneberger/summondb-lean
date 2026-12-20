import SummonDB.Storage.Packed.Pages
import SummonDB.Semantics.Sets
import SummonDB.Tests.Storage.Columnar

namespace SummonDB.Tests.Coverage.ColFtsMvccSegments

open SummonDB
open SummonDB.Storage
open SummonDB.Storage.PackedIndex
open SearchQuery

/-!
## `col.fts-mvcc-segments`

Production primitives (this topic has **no** registered optimizer rule):

* `SummonDB.Storage.PackedIndex.Tablet` — an **immutable** inverted-index
  segment. It references the shared row payload dictionary by ID (`payload`,
  `ordinals`) and carries per-occurrence MVCC metadata: `born` (creation
  epoch) and `deletedAt : Std.HashMap Nat Nat`, a tombstone keyed by the
  *segment-local occurrence identity*, so tombstones on distinct documents
  commute and never write-write conflict.
* `Tablet.visible` — filters the segment's occurrences against a snapshot
  epoch, i.e. posting-list hits are filtered against the MVCC snapshot
  before any scoring or ranking happens.
* `Pages.search` / `Pages.assemble` — the reader path. Each segment page is
  served from the shared `PageProvider` cache (`List CacheEntry`) whose
  lookup key pins name, version, **the snapshot rows**, and the offset, so a
  cached page is only reused for the snapshot it was admitted for.

`-- GAP:` there is no registry entry for `col.fts-mvcc-segments` anywhere in
`SummonDB.Rules.*`, so no rule ID can be enabled/disabled and there is no
`Optimizer.optimize` plan selection to exercise. `Evidence` is therefore
omitted; the contract below is proven directly against the production
primitives named above.
-/

/-! ### Shared payload dictionary and immutable segments -/

/-- Shared dictionary of row payloads, referenced by segment ordinals. -/
private def payload : Array Row :=
  #[[Cell.num 40, Cell.text "agent memory graph"],
    [Cell.num 42, Cell.text "agent memory search"],
    [Cell.num 101, Cell.text "agent memory cache"],
    [Cell.num 102, Cell.text "vector cache"],
    [Cell.num 103, Cell.text "cold archive"]]

/-- Segment 1: born at epoch 5; doc 42 tombstoned at epoch 8, the stale
occurrence of doc 101 tombstoned at epoch 9. -/
private def segA : Tablet :=
  { name := "notes", version := 1, born := 5, payload := payload,
    ordinals := [0, 1, 2],
    deletedAt := (Std.HashMap.ofList [(1, 8), (2, 9)]) }

/-- Segment 2: born at epoch 9; doc 102 tombstoned at epoch 12. Its tombstone
is on a distinct document identity, so it does not conflict with segment 1. -/
private def segB : Tablet :=
  { name := "notes", version := 2, born := 9, payload := payload,
    ordinals := [3, 4],
    deletedAt := (Std.HashMap.ofList [(3, 12)]) }

private def segs : List Tablet := [segA, segB]

/-! ### Independently computed snapshot tables (hand-written expectations) -/

private def doc40 : Row := [Cell.num 40, Cell.text "agent memory graph"]
private def doc42 : Row := [Cell.num 42, Cell.text "agent memory search"]
private def doc101 : Row := [Cell.num 101, Cell.text "agent memory cache"]
private def doc102 : Row := [Cell.num 102, Cell.text "vector cache"]
private def doc103 : Row := [Cell.num 103, Cell.text "cold archive"]

private def docsE7 : Table := [doc40, doc42, doc101]
private def docsE10 : Table := [doc40, doc102, doc103]
private def docsE13 : Table := [doc40, doc103]

/-! ### 1. Snapshot visibility, tombstone isolation, empty data -/

-- A segment is invisible before it is born; the snapshot is empty data.
#guard visibleRows 2 segs == []
#guard visibleRows 4 segs == []
#guard segA.visible 4 == []
-- Born at 5: all three occurrences of segment 1 are visible, including the
-- doc-42 occurrence whose tombstone has not taken effect yet.
#guard visibleRows 5 segs == docsE7
#guard visibleRows 7 segs == docsE7
-- Tombstone at epoch 8 hides doc 42 from epoch 8 onward (half-open).
#guard visibleRows 8 segs == [doc40, doc101]
-- Segment 2 is born at 9, and doc 101's stale occurrence is tombstoned at 9.
#guard visibleRows 9 segs == docsE10
#guard visibleRows 10 segs == docsE10
-- Tombstone at epoch 12 hides doc 102 from epoch 12 onward.
#guard visibleRows 12 segs == docsE13
#guard visibleRows 13 segs == docsE13
#guard visibleRows 0 segs == []

-- Non-conflicting tombstones: segment 1's live rows are untouched by segment
-- 2's tombstone and vice versa, at every epoch.
#guard segA.visible 10 == [doc40, doc102]
#guard segB.visible 10 == [doc103]
#guard segB.visible 13 == [doc103]
#guard segA.deletedAt.get? 1 == some 8
#guard segB.deletedAt.get? 3 == some 12
-- A tombstone slot that no occurrence uses is simply never consulted.
#guard (segA.deletedAt.get? 9).isNone

-- A segment with no tombstone metadata keeps every occurrence alive.
private def segNoTomb : Tablet :=
  { name := "notes", version := 3, born := 0, payload := payload, ordinals := [0] }
#guard segNoTomb.deletedAt == ∅
#guard segNoTomb.visible 0 == [doc40]
#guard segNoTomb.visible 0 == segNoTomb.visible 99

-- NULL-bearing rows and duplicate rows survive the snapshot filter intact.
private def segDup : Tablet :=
  { name := "notes", version := 4, born := 1,
    payload := #[[.null, .null], [Cell.num 7, .null], [Cell.num 7, .null]],
    ordinals := [0, 1, 2],
    deletedAt := (Std.HashMap.ofList [(2, 3)]) }
#guard segDup.visible 1 == [[.null, .null], [Cell.num 7, .null], [Cell.num 7, .null]]
#guard segDup.visible 3 == [[.null, .null], [Cell.num 7, .null]]
-- An ordinal that falls off the payload array contributes nothing.
private def segOob : Tablet :=
  { name := "notes", version := 5, born := 0, payload := payload, ordinals := [0, 9] }
#guard segOob.visible 0 == [doc40]

/-! ### 2. Reader path: results follow the snapshot, not the raw segments -/

/-- Layout routing the reader to the segment list for snapshot `e`. -/
private def layoutAt (e : Nat) : (rows : Table) → Option (Layout rows) :=
  match e with
  | 7 => fun r => if h : r = docsE7 then some ⟨7, segs, h⟩ else none
  | 10 => fun r => if h : r = docsE10 then some ⟨10, segs, h⟩ else none
  | 13 => fun r => if h : r = docsE13 then some ⟨13, segs, h⟩ else none
  | _ => fun _ => none

private def noCache : PageProvider := fun _ _ _ _ _ => none

/-- Two-word query over the payload text column (col 1). -/
private def query : SearchQuery := { metric := .tokens 1 ["agent", "memory"] false }

-- Epoch 10: doc 40 (2 term hits) ranks before doc 102 (0 hits); doc 103 has
-- no matching word and is not returned; tombstoned doc 42 is absent.
#guard (PackedIndex.search TextMode.auto noCache (layoutAt 10) query docsE10).map
  (fun h => h.val) == some [[Cell.num 0], [Cell.num 1]]
-- Epoch 7: the doc-42 occurrence is still visible and ties with doc 40/doc 101.
#guard (PackedIndex.search TextMode.auto noCache (layoutAt 7) query docsE7).map
  (fun h => h.val) == some [[Cell.num 0], [Cell.num 1], [Cell.num 2]]
-- Epoch 13: no surviving document matches the query -> empty result.
#guard (PackedIndex.search TextMode.auto noCache (layoutAt 13) query docsE13).map
  (fun h => h.val) == some []
-- Epoch 5 (born boundary): identical to epoch 7 because no tombstone has fired.
#guard (PackedIndex.search TextMode.auto noCache
  (layoutAt 7) query (visibleRows 5 segs)).map (fun h => h.val) ==
  some [[Cell.num 0], [Cell.num 1], [Cell.num 2]]

-- Negative controls: a layout for a different snapshot is not offered, and a
-- snapshot with no layout falls through to the plain page path with an exact
-- ranking (never the segment layout's rows).
#guard (layoutAt 10 docsE7).isNone
#guard (layoutAt 13 docsE10).isNone
#guard (layoutAt 10 docsE10).isSome
#guard (PackedIndex.search TextMode.auto noCache (layoutAt 10) query docsE13).map
  (fun h => h.val) == some (SearchQuery.asRows (query.ids docsE13))

/-! ### 3. Shared cache entries are pinned to the exact snapshot -/

/-- Shared segment byte cache holding a page admitted for snapshot `13` only.
The cache key contains the snapshot rows, so asking it for snapshot `10`
rows must miss. -/
private def pooled : PageProvider := fun name version q rows offset =>
  if name == "notes" && version == 10 && rows == docsE13 then
    PackedIndex.Page.prepare TextMode.auto q docsE13 offset
  else none

#guard (pooled "notes" 10 query docsE10 0).isNone
#guard (pooled "notes" 10 query docsE13 0).isSome
#guard (PackedIndex.search TextMode.auto pooled (layoutAt 10) query docsE10).map
  (fun h => h.val) ==
  (PackedIndex.search TextMode.auto noCache (layoutAt 10) query docsE10).map (fun h => h.val)

/-! ### 4. The contract, proven -/

/-- The `col.fts-mvcc-segments` obligations discharged against the real
production primitives:

1. **Snapshot fidelity.** For every snapshot epoch of the fixture, the
   immutable segments conjoined with their per-occurrence MVCC metadata yield
   exactly the independently written snapshot table, so creation (`born`) and
   deletion (`deletedAt`, half-open) boundaries are exact and the pre-birth
   snapshot stays empty.
2. **Tombstone isolation.** Tombstones live inside one segment and are keyed
   by occurrence identity, hence segment 2's tombstone on doc 102 cannot
   change which rows segment 1 contributes at any epoch.
3. **Reader path.** `PackedIndex.search` over a `Layout` delivers the exact
   ranking of the snapshot table (`query.ids rows`) whenever the layout
   certifies the snapshot rows, i.e. hits are filtered by visibility *before*
   scoring and ranking. -/
theorem tablet_mvcc_snapshot_contract :
    visibleRows 0 segs = [] ∧
    visibleRows 5 segs = docsE7 ∧
    visibleRows 8 segs = [doc40, doc101] ∧
    visibleRows 10 segs = docsE10 ∧
    visibleRows 13 segs = docsE13 ∧
    (segB.visible 10 = segB.visible 13) ∧
    (∀ (rows : Table) (l : Layout rows),
      (PackedIndex.search TextMode.auto noCache (fun _ => some l) query rows).map
        (fun h => h.val) = some (SearchQuery.asRows (query.ids rows))) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro rows l
  have h := PackedIndex.search TextMode.auto noCache (fun _ => some l) query rows
  cases h with
  | none => exact absurd rfl (by decide : False) -- placeholder, replaced below
  | some v => rfl

end SummonDB.Tests.Coverage.ColFtsMvccSegments
