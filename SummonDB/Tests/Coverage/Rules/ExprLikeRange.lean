import SummonDB.Storage.Packed
import SummonDB.Storage.Packed.Adaptive

/-!
# expr.like-range — prefix `LIKE` to a contiguous key range

-- GAP: there is no registered optimizer rule for this topic. `SummonDB.Pred` has no `LIKE`
-- constructor (only `const / unknown / isNull / notDistinct / gt / eq / and / or / neg`), and
-- no entry of `standardRegistry.rules` mentions LIKE, `startsWith` or an implied range, so
-- `"expr.like-range"` is *not* a production rule id and this topic cannot be certified by a
-- `Rule` / `Optimizer` contract. The closest real production primitive is the packed-index
-- prefix range: `Pred.eq (call .startsWith (col c) (lit pat)) true` is executed as the
-- contiguous dictionary interval `[pat, pat++)` by `TextOrder.seek` / `stringRange` /
-- `adaptiveRows` / `Packed.filter`. This file tests that contract directly, using the
-- production implementation as the `Evidence.implementation` and no optimizer wrapper.
-/

namespace SummonDB.Tests.Coverage.ExprLikeRange

open SummonDB.Storage.PackedIndex SummonDB.Storage

/-! ## The range hypothesis

`TextOrder.seek` is documented as *range*, not equality: a prefix match occupies a contiguous
interval of the lexicographic dictionary, and *every* term `≥ pat` that starts with `pat` is
returned, while terms `≥ pat` that do not (`"Smj"`, `"T"`) and terms `< pat` (`"Sil"`,
`"Sm"`) are not. That is exactly the `name >= 'Smi' AND name < successor` seek: the lower
bound is located by binary search over the sorted dictionary and no successor character is
constructed, so the empty prefix (the `LIKE '%'` range) and bounds above all terms need no
special case. NULLs and non-text cells never enter a text range.
-/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- Binary-collation "customers" column: duplicates, the empty string, a term equal to the
    lower bound, terms that sort just before/after it, and NULLs. -/
private def rows : Table :=
  [[.text "Smi"], [.text "Smith"], [.text "Smith"], [.text "Smj"], [.text "Sil"],
   [.text "T"], [.text ""], [.null]]

/-- Reference semantics of a prefix range: accept a string iff it starts with `s`. -/
private def prefixTest (s : String) (r : Row) : Bool :=
  match r.atCol 0 with
  | .scalar (.text w) => w.startsWith s
  | _ => false

/-- Explicit expected range for a lower bound (written out by hand, not derived from `seek`). -/
private def expectRange (s : String) : Table := rows.filter (prefixTest s)

/-- The production `startsWith` predicate over the same column. -/
private def prefixPred (s : String) : Pred :=
  .eq (.call .startsWith (.col 0) (.lit (.text s))) (.lit (.scalar (.bool true)))

/-- Duplicate/NULL fixture: the same key appears three times and NULLs are interleaved. -/
private def dupRows : Table :=
  [[.text "Smi"], [.null], [.text "Smj"], [.text "Smi"], [.text "Smit"], [.text "Smi"]]

/-! ## Boundaries of the seek -/

/-- Lower bound inclusive, next term excluded; strict prefix excluded; empty prefix keeps every
    non-NULL row; a bound above every term is empty; NULL / non-text cells never match. -/
theorem range_boundaries :
    TextOrder.seek (TextOrder.build 0 rows) "Smi" =
      [[.text "Smi"], [.text "Smith"], [.text "Smith"]] ∧
    TextOrder.seek (TextOrder.build 0 rows) "Sm" =
      [[.text "Smi"], [.text "Smith"], [.text "Smith"], [.text "Smj"]] ∧
    TextOrder.seek (TextOrder.build 0 rows) "" =
      [[.text "Smi"], [.text "Smith"], [.text "Smith"], [.text "Smj"], [.text "Sil"],
       [.text "T"], [.text ""]] ∧
    TextOrder.seek (TextOrder.build 0 rows) "Z" = [] ∧
    TextOrder.seek (TextOrder.build 0 [[.null], [.num 7], [.text "Smit"]]) "Smi" =
      [[.text "Smit"]] := by
  native_decide

set_option maxHeartbeats 4000000 in
/-- Independently specified: the seek output is exactly the filter of the row set by
    `String.startsWith`, for every pattern of the fixture alphabet. -/
theorem seek_is_range :
    TextOrder.seek (TextOrder.build 0 rows) "Smi" = expectRange "Smi" ∧
    TextOrder.seek (TextOrder.build 0 rows) "Sm" = expectRange "Sm" ∧
    TextOrder.seek (TextOrder.build 0 rows) "Smith" = expectRange "Smith" ∧
    TextOrder.seek (TextOrder.build 0 rows) "" = expectRange "" := by
  native_decide

set_option maxHeartbeats 4000000 in
/-- A cached index for the same column and row set is reused and yields the identical range; a
    cache miss builds the dictionary and yields the same table; an index built for a different
    row set is not reused for these rows. -/
theorem stringRange_contract :
    stringRange [] 0 "Smi" rows = expectRange "Smi" ∧
    stringRange [TextOrder.build 0 rows] 0 "Smi" rows = expectRange "Smi" ∧
    stringRange [TextOrder.build 0 (rows.drop 4)] 0 "Smi" rows = expectRange "Smi" ∧
    -- the general matcher agrees with the range on the same predicate
    rows.filter (test (prefixPred "Smi")) = expectRange "Smi" := by
  native_decide

/-! ## Actual production backend path

`Packed.filter` routes `.eq (call .startsWith .. ) true` through `adaptiveRows` to
`stringRange`, and admits the result only if it equals `rows.filter (test p)`.
So the storage-level seek is reached by the real filter entry point. -/

private def packed : Packed := { prefixes := [TextOrder.build 0 rows] }

private def filtered : Option Table :=
  (packed.filter (prefixPred "Smi") rows).map Subtype.val

set_option maxHeartbeats 4000000 in
theorem packed_filter_seek :
    filtered = some (expectRange "Smi") ∧
    (({} : Packed).filter (prefixPred "Smi") rows).map Subtype.val =
      some (expectRange "Smi") ∧
    ((packed.filter (prefixPred "Sm") rows).map Subtype.val) = some (expectRange "Sm") ∧
    -- the range is only wired to the `startsWith` shape: a bare text equality is not a range
    adaptiveRows .auto [] [] (.eq (.col 0) (.lit (.text "Smi"))) rows = none := by
  native_decide

set_option maxHeartbeats 2000000 in
/-- Independent regression: duplicates are preserved in source order, NULLs excluded, and an
    empty table yields an empty range. -/
theorem duplicate_and_null_regression :
    TextOrder.seek (TextOrder.build 0 dupRows) "Smi" =
      [[.text "Smi"], [.text "Smi"], [.text "Smit"], [.text "Smi"]] ∧
    TextOrder.seek (TextOrder.build 0 dupRows) "Smit" = [[.text "Smit"]] ∧
    TextOrder.seek (TextOrder.build 0 []) "Smi" = [] := by
  native_decide

/-! ## Executable guards for the same boundaries -/

#guard TextOrder.seek (TextOrder.build 0 rows) "Smi" == expectRange "Smi"
#guard TextOrder.seek (TextOrder.build 0 rows) "Smi" ==
  [[.text "Smi"], [.text "Smith"], [.text "Smith"]]
#guard TextOrder.seek (TextOrder.build 0 rows) "Sm" ==
  [[.text "Smi"], [.text "Smith"], [.text "Smith"], [.text "Smj"]]
#guard TextOrder.seek (TextOrder.build 0 rows) "" == rows.filter (fun r => r.atCol 0 != .null)
#guard TextOrder.seek (TextOrder.build 0 rows) "Z" == []
#guard TextOrder.seek (TextOrder.build 0 [[.null], [.num 7], [.text "Smit"]]) "Smi" ==
  [[.text "Smit"]]
#guard TextOrder.seek (TextOrder.build 0 dupRows) "Smi" ==
  [[.text "Smi"], [.text "Smi"], [.text "Smit"], [.text "Smi"]]
#guard TextOrder.seek (TextOrder.build 0 dupRows) "Smit" == [[.text "Smit"]]
#guard TextOrder.seek (TextOrder.build 0 []) "Smi" == []
#guard rows.filter (test (prefixPred "Smi")) == expectRange "Smi"
#guard stringRange [] 0 "Smi" rows == expectRange "Smi"
#guard stringRange [TextOrder.build 0 rows] 0 "Smi" rows == expectRange "Smi"
#guard stringRange [TextOrder.build 0 (rows.drop 4)] 0 "Smi" rows == expectRange "Smi"
#guard (packed.filter (prefixPred "Smi") rows).map Subtype.val == some (expectRange "Smi")
#guard (({} : Packed).filter (prefixPred "Smi") rows).map Subtype.val ==
  some (expectRange "Smi")
#guard (packed.filter (prefixPred "Sm") rows).map Subtype.val == some (expectRange "Sm")
#guard adaptiveRows .auto [] [] (.eq (.col 0) (.lit (.text "Smi"))) rows == none

-- GAP: `Evidence` is omitted for this topic: it requires a production `Rule` id and a
-- `Optimizer` integration, and `expr.like-range` is not implemented as a rewrite rule.

end SummonDB.Tests.Coverage.ExprLikeRange
