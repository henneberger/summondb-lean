import SummonDB.Storage.Packed
import SummonDB.Storage.Packed.Adaptive
import SummonDB.Verification.Coverage

/-!
# `col.fst-prefix-skip` — contract for the production prefix/trie dictionary

`-- GAP: No rewrite rule is registered for prefix or wildcard acceleration. The topic`
`-- GAP: id "col.fst-prefix-skip" is absent from `standardRegistry.rules` and from the`
`-- GAP: `Verification.topics` inventory, so no `Evidence` entry is emitted and nothing`
`-- GAP: below claims a registered rule or a cheaper plan.`

## Production declarations this file exercises (confirmed by reading the sources)

* `SummonDB.Storage.PackedIndex.TextOrder` / `TextOrder.seek`
  (`SummonDB/Storage/Packed/Adaptive.lean:48,57`) — the trie/FST-shaped term
  dictionary: a single lexicographically sorted `Array (String × Nat)`. `seek`
  binary-searches a lower bound and then collects only the contiguous matching term
  block, restoring source order via `byId`
  (`SummonDB/Storage/Packed/Numeric.lean:129`).
* `stringRange` (`Adaptive.lean:76`) — uses a prepared `TextOrder` when present and
  *builds one on demand* otherwise. Because that build-on-demand branch exists, no
  cost claim is made here, only exactness.
* `adaptiveRows` (`Adaptive.lean:82`) — the dispatch site: exactly the two
  `startsWith` predicate shapes of `Adaptive.lean:86-87`, and only under
  `RangeMode.cracking` (`auto | lanes | sliced | folded | blocks | cracking`,
  `Numeric.lean:87`). There is no `LIKE` or regex operator in `Pred`
  (`IR/Predicates/Core.lean`), so the topic's wildcard/regex forms have no production
  counterpart; the reachable counterpart is `SearchMetric.prefixes` /
  `SearchMetric.contains` (`IR/Relational/Search.lean`) whose semantics live in
  `SearchMetric.score` (`Semantics/Search.lean`).
* `SummonDB.Storage.Packed.filter` (`Storage/Packed.lean:27`) — the real consumer. It
  tries `selections`, then `keys`, then `fragments`, then `adaptiveRows`, and returns
  a table only paired with the certificate `out = rows.filter (test p)`, so the
  accelerator can never change the answer.
* `TableFunction.run` (`Semantics/Sets.lean:21`) evaluates
  `.tableFunctionScan (.search q t)` to `SearchQuery.asRows (q.ids t)`, and
  `Packed.ranked`/`Packed.offer` (`Storage/Packed.lean:47,77`) route that same node
  into `PackedIndex.search`.
-/

namespace SummonDB.Tests.Coverage.ColFstPrefixSkip

open SummonDB SummonDB.Storage SummonDB.Storage.PackedIndex Verification

/-! ## Fixture: a string column with NULLs, duplicates and near-miss terms -/

private def rows : Table :=
  [[.scalar (.text "/v2/checkout/orders")],
   [.scalar (.text "/v2/catalog")],
   [.null],
   [.scalar (.text "/v2/checkout")],
   [.scalar (.text "/v2/checkout")],
   [.scalar (.text "/v2/checkouts")],
   [.scalar (.text "/v10/checkout")],
   [.scalar (.text "/V2/checkout")],
   [.scalar (.num 7)],
   [.scalar (.text "")]]

/-- The prefix predicate shape recognized by `adaptiveRows` (`Adaptive.lean:86`). -/
private def startsWithPred (pat : String) : Pred :=
  .eq (.call .startsWith (.col 0) (.lit (.scalar (.text pat)))) (.lit (.scalar (.bool true)))

/-- The second accepted operand order (`Adaptive.lean:87`). -/
private def flippedPred (pat : String) : Pred :=
  .eq (.lit (.scalar (.bool true))) (.call .startsWith (.col 0) (.lit (.scalar (.text pat))))

private def ordered : List TextOrder := [TextOrder.build 0 rows]

/-! ## 1. Dictionary content, written out literally -/

set_option maxHeartbeats 2000000 in
/-- Independent expected dictionary: text cells only (the NULL row and the integer
cell contribute no term), sorted lexicographically, duplicates retained so both row
ids of `"/v2/checkout"` stay in the term block. -/
theorem dictionary_shape :
    ((TextOrder.build 0 rows).terms.toList.map Prod.fst) =
      ["", "/V2/checkout", "/v10/checkout", "/v2/catalog", "/v2/checkout",
       "/v2/checkout", "/v2/checkout/orders", "/v2/checkouts"] ∧
    (TextOrder.build 0 rows).terms.size = 8 := by native_decide

/-- A prepared index is the only thing `stringRange` reads from the list, so the
prepared list and the empty (build-on-demand) list agree for every prefix. -/
theorem prepared_equals_fallback (pat : String) :
    stringRange ordered 0 pat rows = stringRange [] 0 pat rows := by simp [stringRange, ordered]; split <;> simp_all

/-! ## 2. Explicit expected tables: exact, empty, negative and near miss -/

set_option maxHeartbeats 4000000 in
/-- Hand-written production results. `"/v2/co"` keeps the duplicate `"/v2/checkout"`
rows, `""` keeps all eight text rows, `"/nope/"` keeps none, the empty table stays
empty, and the NULL and integer rows never appear. -/
theorem regression_prefix_tables :
    stringRange [] 0 "/v2/" rows =
      [[.scalar (.text "/v2/checkout/orders")], [.scalar (.text "/v2/catalog")],
       [.scalar (.text "/v2/checkout")], [.scalar (.text "/v2/checkout")],
       [.scalar (.text "/v2/checkouts")]] ∧
    stringRange [] 0 "/v2/co" rows = [] ∧
    stringRange [] 0 "/v2/checkout" rows =
      [[.scalar (.text "/v2/checkout/orders")], [.scalar (.text "/v2/checkout")],
       [.scalar (.text "/v2/checkout")], [.scalar (.text "/v2/checkouts")]] ∧
    stringRange [] 0 "/v10/" rows = [[.scalar (.text "/v10/checkout")]] ∧
    stringRange [] 0 "/V2/" rows = [[.scalar (.text "/V2/checkout")]] ∧
    stringRange [] 0 "/nope/" rows = [] ∧
    (stringRange [] 0 "" rows).length = 8 ∧
    stringRange [] 0 "/v2/" [] = [] ∧
    stringRange [] 0 "" [] = [] := by native_decide

set_option maxHeartbeats 4000000 in
/-- The index agrees with the predicate itself on every recorded prefix, including the
case-sensitivity near miss `"/V2/"` and the sibling near misses `"/v10/"` and
`"/v2/checkouts"`. -/
theorem regression_index_agrees_with_predicate :
    [("/v2/", true), ("/v2/co", true), ("", true), ("/v2/checkout", true),
     ("/v2/checkouts", true), ("/nope/", false), ("/V2/", true),
     ("/v10/", true)].all (fun (pat, _) =>
      stringRange ordered 0 pat rows == stringRange [] 0 pat rows &&
      (stringRange [] 0 pat rows).all (fun r => test (startsWithPred pat) r) &&
      ((stringRange [] 0 pat rows).length ==
        (rows.filter (test (startsWithPred pat))).length)) = true := by native_decide

/-! ## 3. The real consumer: `Storage.Packed.filter` and `adaptiveRows` -/

private def packedWithIndex : Storage.Packed :=
  { text := .auto, numeric := .cracking, prefixes := ordered }

private def packedNoIndex : Storage.Packed := { text := .auto, numeric := .cracking }

#guard (packedWithIndex.filter (startsWithPred "/v2/") rows).map Subtype.val =
  some (rows.filter (test (startsWithPred "/v2/")))
#guard (packedWithIndex.filter (startsWithPred "/nope/") rows).map Subtype.val = some []
#guard (packedWithIndex.filter (startsWithPred "") rows).map Subtype.val =
  some (rows.filter (test (startsWithPred "")))
-- The unindexed fallback answers identically: acceleration is never a correctness
-- dependency.
#guard (packedNoIndex.filter (startsWithPred "/v2/") rows).map Subtype.val =
  some (rows.filter (test (startsWithPred "/v2/")))
-- `adaptiveRows` consults `stringRange` for `.startsWith` regardless of `RangeMode`.
#guard adaptiveRows .auto [] ordered (startsWithPred "/v2/") rows =
  some (rows.filter (test (startsWithPred "/v2/")))
-- Near miss: a non-prefix predicate on the same column with no cracking index.
#guard (adaptiveRows .cracking [] ordered (.gt (.col 0) (.lit (.scalar (.num 3)))) rows).isNone
-- Near miss: the prefix predicate applied to a different column than the index.
#guard adaptiveRows .cracking [] ordered
  (.eq (.call .startsWith (.col 1) (.lit (.scalar (.text "/v2/"))))
    (.lit (.scalar (.bool true)))) rows = some []
-- The flipped operand order is recognized and returns the same table.
#guard adaptiveRows .cracking [] ordered (flippedPred "/v2/") rows =
  adaptiveRows .cracking [] ordered (startsWithPred "/v2/") rows
-- Empty data answers exactly, whether or not the index covers it.
#guard adaptiveRows .cracking [] [] (startsWithPred "/v2/") [] = some [] ∧
  (stringRange [] 0 "" []).length = 0

/-! ## 4. The search consumer: posting list and ranked ids -/

private def prefixQuery (pat : String) : SearchQuery :=
  { metric := .prefixes 0 [pat], residual := startsWithPred pat }

/-- The residual path of the posting list is exactly the production
`t.zipIdx.filterMap q.hit`, so the ranked path and the residual path coincide. -/
theorem posting_residual_eq (pat : String) (t : Table) :
    (PostingList.build (prefixQuery pat).metric t).residual (prefixQuery pat).residual =
      t.zipIdx.filterMap (prefixQuery pat).hit :=
  PostingList.residual_eq (prefixQuery pat) t
    (PostingList.build (prefixQuery pat).metric t)

/-- Hand-written ranked ids: `"/v2/checkout"` returns the duplicate rows 3 and 4, the
case-mismatched near miss `"/V2/"` returns only row 7, `"/v2/"` returns rows
0,1,3,4,5 (the empty-string row and the NULL/int rows never match), and `"/nope/"`
returns nothing. -/
theorem ranked_ids :
    (prefixQuery "/v2/checkout").ids rows = [0, 3, 4, 5] ∧
    (prefixQuery "/V2/").ids rows = [7] ∧
    (prefixQuery "/nope/").ids rows = [] ∧
    (prefixQuery "/v2/").ids rows = [0, 1, 3, 4, 5] := by native_decide

/-- An unsatisfiable residual is honoured on the ranked path too (positive control for
`PostingList.residual`). -/
theorem ranked_residual_honoured :
    ({ prefixQuery "/v2/" with residual := .const false } : SearchQuery).ids rows = [] := by native_decide

/-! ## 5. The search node reaches this dictionary through the real executor -/

/-- A `prefixes` search node evaluated by `Node.exec` delivers exactly `q.ids` as row
ids, the same contract the ranked packed path discharges. -/
theorem search_node_ids :
    (DAG.Node.tableFunctionScan (.search (prefixQuery "/v2/checkout") rows)).exec
        (fun _ => rows) (fun _ => []) =
      SearchQuery.asRows ((prefixQuery "/v2/checkout").ids rows) ∧
    (DAG.Node.tableFunctionScan (.search (prefixQuery "/nope/") rows)).exec
        (fun _ => rows) (fun _ => []) = [] := by native_decide

end SummonDB.Tests.Coverage.ColFstPrefixSkip
