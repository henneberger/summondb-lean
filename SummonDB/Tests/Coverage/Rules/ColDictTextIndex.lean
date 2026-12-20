import SummonDB.Storage.Packed.Pages
import SummonDB.Verification.Coverage

/-!
# `col.dict-text-index` — Dictionary-Level Full-Text Index (contract test)

`-- GAP: no rewrite rule with id `col.dict-text-index` is registered in the
-- production registries inspected (`storageRules` only ships
-- `storage.prewhere-order` / `storage.calc-prewhere-order`). The actual
-- production primitive implementing a dictionary-level full-text index is
-- `SummonDB.Storage.PackedIndex.textHits` (mode `.dictionary`), which builds
-- its inverted index over the *distinct* dictionary entries of the text
-- column (`dictionary` in `SummonDB/Storage/Packed/Text.lean`), evaluates the
-- search metric once per unique string (`scores`), and then resolves the
-- dictionary ids back to table doc ids via `rows.zipIdx`.

This file therefore exercises that real primitive (and the certified page
admission `Page.prepare`) directly on a `logs`-style column with repeated
templates, NULLs and duplicates, and pins the exact emitted hit streams.
-/

namespace SummonDB.Tests.Coverage.ColDictTextIndex

open SummonDB
open SummonDB.Storage.PackedIndex

/-! ## Fixture: a `logs`-like text column with repeated dictionary entries -/

/-- Column 0 holds log templates. Rows 0 and 3 repeat `"connection timeout"`,
rows 1 and 6 repeat `"read ok"`, row 2 is NULL. 6 non-NULL text rows collapse
to 4 distinct dictionary entries. -/
private def table : Table :=
  [[Cell.text "connection timeout"],
   [Cell.text "read ok"],
   [Cell.null],
   [Cell.text "connection timeout"],
   [Cell.text "write timeout"],
   [Cell.text "connection reset"],
   [Cell.text "read ok"]]

/-- The empty column: dictionary-level index must emit no hits. -/
private def emptyTable : Table := []

/-- A column that is all NULL: no dictionary entries, no hits. -/
private def nullOnly : Table := [[Cell.null], [Cell.null]]

/-- The search query from the topic example: `text_match(message, 'connection')`. -/
private def connectionQuery : SearchQuery :=
  { metric := .tokens 0 ["connection"] false }

/-! ## The dictionary-level full-text index contract

`textHits .dictionary` is the dictionary-level index path: it indexes each
distinct string once (the "50K unique strings" of the topic) instead of once
per row, then maps matching `dictId`s back to table `docId`s.
-/

/-- Dictionary-level index for `text_match(message, 'connection')`:
the two distinct matching templates are `"connection timeout"` (docIds 0, 3)
and `"connection reset"` (docId 5), each scoring `-1`. -/
private def dictHits : Option (List SearchQuery.Hit) :=
  textHits .dictionary (.tokens 0 ["connection"] false) table

/-- Document-level (per-row) index for the same query, via the token path. -/
private def docHits : Option (List SearchQuery.Hit) :=
  textHits .terms (.tokens 0 ["connection"] false) table

/-- The dictionary-level index must give exactly the same hit stream as the
document-level index (same docIds, same scores, same order), because scoring a
deduplicated dictionary entry once and reusing the value for every row is
sound: a row's score depends only on its string. -/
theorem dictIndex_sound :
    dictHits = some [((-1 : ℚ), (0 : Nat)), ((-1 : ℚ), 3), ((-1 : ℚ), 5)] ∧
    dictHits = docHits := by
  decide

/-- The dictionary-level index really shrinks the indexed text: the fixture has
6 non-NULL text rows but only 4 distinct strings, and every row's text is a
dictionary entry. -/
theorem dictIndex_shrinks :
    ((table.filterMap (textAt 0)).eraseDups).length = 4 ∧
    (table.filterMap (textAt 0)).length = 6 ∧
    (table.filterMap (textAt 0)).all
      (fun s => ((table.filterMap (textAt 0)).eraseDups).contains s) = true := by
  decide

/-! ## Independent regression: boundaries, prefixes, contains, and page admission -/

/-- Independent concrete expectations at the boundaries of the dictionary index:
empty table, all-NULL column, `requireAll` token mode, prefix and infix
metrics, and the certified page admission (`Page.prepare`) that validates the
dictionary-level stream against the exact per-row hits. -/
theorem regression :
    -- empty data and NULL-only data produce no dictionary hits
    textHits .dictionary (.tokens 0 ["connection"] false) emptyTable = some [] ∧
    textHits .dictionary (.tokens 0 ["connection"] false) nullOnly = some [] ∧
    textHits .dictionary (.tokens 0 ["connection"] true) nullOnly = some [] ∧
    -- `requireAll` token mode: only the two `"connection timeout"` rows match
    textHits .dictionary (.tokens 0 ["connection", "timeout"] true) table =
      some [((-1 : ℚ), (0 : Nat)), ((-1 : ℚ), 3)] ∧
    -- `requireAll` token mode, no row has every term
    textHits .dictionary (.tokens 0 ["connection", "nope"] true) table = some [] ∧
    -- prefix metric over dictionary entries
    textHits .dictionary (.prefixes 0 ["connect"]) table =
      some [((0 : ℚ), (0 : Nat)), ((0 : ℚ), 3), ((0 : ℚ), 5)] ∧
    -- infix (`contains`) metric over dictionary entries
    textHits .dictionary (.contains 0 ["timeout"]) table =
      some [((0 : ℚ), (0 : Nat)), ((0 : ℚ), 3), ((0 : ℚ), 4)] ∧
    -- certified dictionary-level page admission succeeds on this fixture
    (Page.prepare .dictionary connectionQuery table 0).isSome = true := by
  decide

/-! ## Executable guards (interpreter-side, same expectations) -/

#guard ((table.filterMap (textAt 0)).eraseDups).length == 4
#guard (table.filterMap (textAt 0)).length == 6

#guard textHits .dictionary (.tokens 0 ["connection"] false) table ==
  some [((-1 : ℚ), (0 : Nat)), ((-1 : ℚ), 3), ((-1 : ℚ), 5)]
#guard textHits .dictionary (.tokens 0 ["connection"] false) table ==
  textHits .terms (.tokens 0 ["connection"] false) table

#guard textHits .dictionary (.tokens 0 ["connection"] false) emptyTable ==
  some ([] : List SearchQuery.Hit)
#guard textHits .dictionary (.tokens 0 ["connection"] false) nullOnly ==
  some ([] : List SearchQuery.Hit)
#guard textHits .dictionary (.tokens 0 ["connection", "nope"] true) table ==
  some ([] : List SearchQuery.Hit)

#guard textHits .dictionary (.prefixes 0 ["connect"]) table ==
  some [((0 : ℚ), (0 : Nat)), ((0 : ℚ), 3), ((0 : ℚ), 5)]
#guard textHits .dictionary (.contains 0 ["timeout"]) table ==
  some [((0 : ℚ), (0 : Nat)), ((0 : ℚ), 3), ((0 : ℚ), 4)]

#guard (Page.prepare .dictionary connectionQuery table 0).isSome == true

/-! ## Audited evidence -/

def evidence : Evidence :=
  ⟨"col.dict-text-index",
   ``SummonDB.Storage.PackedIndex.textHits,
   ``dictIndex_sound,
   ``SummonDB.Storage.PackedIndex.candidates,
   ``regression,
   "Dictionary-level full-text index over distinct column strings (dictionary " ++
   "mode), resolving dictIds back to table docIds; exact hit streams for " ++
   "tokens/prefixes/contains with NULLs, duplicates, empty data, and Page.prepare."⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ColDictTextIndex
