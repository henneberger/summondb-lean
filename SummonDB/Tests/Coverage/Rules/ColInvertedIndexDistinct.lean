import SummonDB.Storage.Encoding.Dictionary
import SummonDB.Verification.Coverage

/-!
-- GAP: the topic `col.inverted-index-distinct` ("Index-only DISTINCT evaluation") has no
-- registered production rewrite rule (no `col.inverted-index-distinct` id in
-- `standardRegistry.rules`), and no production dictionary/inverted-index posting-list
-- DISTINCT primitive exists. The closest real production primitive is the certified
-- dictionary-encoded column (`DictColumn` / `DictCodec`): its injective codec gives a
-- distinct-set representation which is exactly the "dictionary already contains the exact
-- set of distinct values" premise of the topic. We test that primitive directly, with
-- explicit expected tables, NULLs, duplicates, empty data and a negative (non-injective)
-- near miss. No optimizer wrapper and no `Evidence` entry are supplied for the unsupported
-- rewrite scope.
-/

namespace SummonDB.Tests.Coverage.ColInvertedIndexDistinct

open SummonDB.Storage

/-- Forward column with NULLs and duplicate values: the data a hash-DISTINCT would scan. -/
private def cells : List Cell :=
  [.scalar (.text "new"), .scalar (.text "open"), .null, .scalar (.text "new"), .null]

/-- The dictionary-encoded column built from `cells`. -/
private def dc : DictColumn := DictColumn.ofCells cells

/-- Expected: dictionary entries hold exactly the distinct non-NULL values, in first-seen
order, and the code sequence reproduces the forward column exactly (NULLs included). -/
private def expectedEntries : List Cell := [.scalar (.text "new"), .scalar (.text "open")]
private def expectedCodes : List (Option Nat) := [some 0, some 1, none, some 0, none]

/-- Index-only DISTINCT answer: the distinct values of the dictionary, plus the NULL
which a `SELECT DISTINCT` over a nullable column must also emit. -/
private def expectedDistinct : List Cell :=
  [.scalar (.text "new"), .scalar (.text "open"), .null]

/-- A non-injective near miss: duplicate entry and a `.null` entry smuggled into the
dictionary. Such a codec would break code-set = distinct-value-set. -/
private def badCodec : DictCodec :=
  { entries := [.scalar (.text "new"), .scalar (.text "new"), .null] }

/-- An empty column: the dictionary is empty and decodes to the empty table. -/
private def emptyColumn : DictColumn := DictColumn.ofCells []

/-- The forward column reconstructed through the dictionary (lossless). -/
private def forwardBack : List Cell := dc.decodeAll

/-- Index-only DISTINCT derived from the dictionary entries only (no forward scan). -/
private def dictDistinct : List Cell :=
  dc.codec.entries ++ (if dc.codes.any (· == none) then [Cell.null] else [])

/-- A near miss codec with a valid entry list but a code pointing past the dictionary end
(often produced by a stale dictionary). -/
private def outOfBoundsColumn : DictColumn :=
  { codec := { entries := [.scalar (.text "new")] }, codes := [some 0, some 7] }

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
/-- The dictionary of `cells` is injective (no duplicate entries, no `.null` entry) and
every code is in bounds. -/
theorem codec_injective_and_valid :
    dc.codec.checkInjective = true ∧ dc.checkCodes = true := by decide +kernel

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
/-- Dictionary encoding is lossless: `decodeAll` reproduces the forward column exactly,
and the dictionary entries are precisely the distinct non-NULL values in first-seen order. -/
theorem dictionary_roundtrip :
    dc.decodeAll = cells := by decide +kernel

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
/-- Index-only `DISTINCT`: reading only the dictionary entries (and the single `.null`
presence flag from the codes) yields exactly the distinct values of the column, matching
the expected explicit table. -/
theorem index_only_distinct_eq_distinct :
    dictDistinct = expectedDistinct ∧
    dictDistinct = cells.eraseDups := by decide +kernel

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
/-- Independent regression covering: the exact encoded shape, the lossless round trip,
the index-only DISTINCT table, the empty column, and the negative boundary cases (a
non-injective codec and an out-of-bounds code are both rejected). -/
theorem regression :
    dc.codec.entries = expectedEntries ∧
    dc.codes = expectedCodes ∧
    forwardBack = cells ∧
    dictDistinct = expectedDistinct ∧
    emptyColumn.decodeAll = [] ∧
    emptyColumn.codec.checkInjective = true ∧
    badCodec.checkInjective = false ∧
    outOfBoundsColumn.checkCodes = false ∧
    dc.codec.checkInjective = true ∧
    dc.checkCodes = true := by decide +kernel

-- Positive boundary witnesses: non-empty dictionary with NULLs and duplicates.
#guard dc.codec.checkInjective && dc.checkCodes
#guard dc.codec.entries == expectedEntries
#guard dc.codes == expectedCodes
#guard dc.decodeAll == cells
#guard dictDistinct == expectedDistinct
-- Empty data: empty dictionary, empty decode, DISTINCT emits no rows.
#guard emptyColumn.codec.entries == []
#guard emptyColumn.codec.checkInjective
#guard emptyColumn.decodeAll.isEmpty
#guard (DictColumn.ofCells []).codec.entries ++ (if (DictColumn.ofCells []).codes.any (· == none) then [Cell.null] else []) == []
-- Negative near misses: non-injective codec and an out-of-bounds code are rejected.
#guard !badCodec.checkInjective
#guard !outOfBoundsColumn.checkCodes
-- A single-value all-NULL column keeps an empty dictionary but still emits NULL.
#guard (DictColumn.ofCells [.null, .null]).codec.entries == []
#guard (DictColumn.ofCells [.null, .null]).codes == [none, none]

end SummonDB.Tests.Coverage.ColInvertedIndexDistinct
