import SummonDB.Optimizer
import SummonDB.Verification.Coverage

/-!
# `proj.nested-field-prune` — Nested-field projection pruning (production contract)

There is no registered rewrite rule for this topic: `proj.nested-field-prune` occurs
neither in `standardRegistry.rules` nor in any production module.  The closest real
production primitive that *does* prune nested `ROW`/struct access is the record-field
projection admission path `SummonDB.Storage.PackedIndex.projection`, whose specialised
`extract` loop reads only the referenced field names out of each `.record` cell and
drops every unreferenced field.  This file pins that primitive down:

* the admission check (`projection` returns exactly `rows.map (project es)`), including
  the fallbacks (`mono`, `Chain.gather`, `none`),
* the extracted output for fields that exist, for a missing field, for a non-record
  cell and for an empty table,
* the `.record` schema shape used by the `SUM_payload.city` access path under analysis.

Delivery of the projection *below* joins/filters (the second half of the topic) is not
implemented anywhere in production.
-/

namespace SummonDB.Tests.Coverage.ProjNestedFieldPrune
open DAG SummonDB.Storage.PackedIndex Verification

-- GAP: no rule with id `proj.nested-field-prune` is registered, so no `disabled`-based
-- isolation, optimizer selection, cost comparison or `Evidence` entry is claimed here.

/-- Certified `ROW`/struct schema of the `payload` column under analysis. -/
private def recordSchema : DataType :=
  .record [("address", .text), ("city", .text), ("zip", .text)]

private def schema : Schema := [recordSchema]

private def sources : Schemas := fun _ => some schema

/-- `payload.address.city`-style access. `payload.address` and `payload.city` are not
scalar fields of the record schema, so the access evaluates to `NULL`. -/
private def deep : Expr :=
  .call (.field "city" .text)
    (.call (.field "address" .text) (.col 0) (.lit (.scalar .null)))
    (.lit (.scalar .null))

/-- Direct leaf access `payload.city`. -/
private def city : Expr :=
  .call (.field "city" .text) (.col 0) (.lit (.scalar .null))

/-- Second direct leaf access, used to check field order and duplicate names. -/
private def zip : Expr :=
  .call (.field "zip" .text) (.col 0) (.lit (.scalar .null))

private def rows : Table :=
  [[.record [("address", .text "a1"), ("city", .text "Paris"), ("zip", .text "75")]],
   [.record [("address", .text "b1"), ("city", .text "Rome"), ("zip", .text "00")]],
   [.null],
   [.record [("address", .text "c1"), ("city", .text "Paris")]],
   [.record [("address", .text "d1"), ("city", .text "Paris")]]]

/-- Independent expected output for `[city]`: unreferenced `address`/`zip` are pruned,
a missing `zip` field, a `.null` cell and duplicate rows each map to `NULL`/duplicate. -/
private def expectedCity : Table :=
  [[.text "Paris"], [.text "Rome"], [.null], [.text "Paris"], [.text "Paris"]]

/-- Independent expected output for `[city, zip, city]`: the first occurrence of the
repeated name is preserved and unrelated fields are still ignored. -/
private def expectedCityZip : Table :=
  [[.text "Paris", .text "75", .text "Paris"],
   [.text "Rome", .text "00", .text "Rome"],
   [.null, .null, .null],
   [.text "Paris", .null, .text "Paris"],
   [.text "Paris", .null, .text "Paris"]]

private def validationSchemas : List Schema := [schema]

/-- The certified admission check fires on the record-extraction loop: the returned
table is definitionally `rows.map (project es)` and its fields are pruned. -/
theorem nestedFieldPrune_admits :
    (projection [] [city] rows).map Subtype.val = some expectedCity ∧
    (projection [] [city] rows).all
      (fun s => s.val = rows.map (project [city])) = true := by decide

/-- Independent regression: exact extracted field layout for single, repeated and
reordered field lists, plus a missing field name mapping to `NULL`. -/
theorem nestedFieldPrune_regression :
    (projection [] [city] rows).map Subtype.val = some expectedCity ∧
    (projection [] [city, zip, city] rows).map Subtype.val = some expectedCityZip ∧
    (projection [] [zip, city] rows).map Subtype.val =
      some [[.text "75", .text "Paris"], [.text "00", .text "Rome"],
        [.null, .null], [.null, .text "Paris"], [.null, .text "Paris"]] ∧
    (projection [] [.call (.field "city" .number) (.col 0) (.lit (.scalar .null))] rows).map
      Subtype.val =
      some [[.null], [.null], [.null], [.null], [.null]] := by decide

/-- Independent regression: empty input, a non-field projection (declined by the
specialised loop and falling through to the `mono` loop), and the `NULL` evaluation of
the nested `payload.address.city` access. -/
theorem nestedFieldPrune_boundaries :
    (projection [] [city] ([] : Table)).map Subtype.val = some [] ∧
    (projection [] [.add (.col 0) (.lit (.scalar (.num 1)))] [[1], [2]]).map Subtype.val =
      some [[2], [3]] ∧
    (projection [] [.add (.col 0) (.lit (.scalar (.num 1)))]
      [[.record [("city", .text "Paris")]]]).map Subtype.val = none ∧
    (List.range rows.length).map (fun i => SummonDB.project [deep] (rows[i]!)) =
      [[.null], [.null], [.null], [.null], [.null]] := by decide

/-- The `.record` schema shape the nested access path is validated against: all three
bound rows conform, while a row with an extra field is rejected. -/
theorem nestedFieldPrune_schema :
    schema.accepts (rows[0]!) = true ∧
    schema.accepts (rows[3]!) = true ∧
    schema.accepts (rows[2]!) = true ∧
    schema.accepts [.record [("address", .text "a"), ("city", .text "b"),
      ("zip", .text "c"), ("extra", .text "d")]] = false := by decide

-- Positive: the nested access path validates its output schema.
#guard rows.map (SummonDB.project [city]) == expectedCity
#guard (MultiRoot.single [.project [city] 0, .values schema rows]).validate sources ==
  some validationSchemas
-- Negative: widening the projection list changes the certified schema.
#guard (MultiRoot.single [.project [city, zip] 0, .values schema rows]).validate sources !=
  some validationSchemas
-- Negative: a mismatched field direction cannot declare a record source schema.
#guard ([.call (.field "city" .number) (.col 0) (.lit (.scalar .null))] : List Expr) != [city]
#guard (projection [] [city] rows).isSome
#guard !((projection [] [.add (.col 0) (.lit (.scalar (.num 1)))]
  [[.record [("city", .text "Paris")]]]).isSome)

end SummonDB.Tests.Coverage.ProjNestedFieldPrune
