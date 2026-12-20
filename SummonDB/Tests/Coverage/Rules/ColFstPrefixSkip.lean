import SummonDB.Storage.Packed.Adaptive
import SummonDB.Optimizer
import SummonDB.Verification.Coverage

/-!
# `col.fst-prefix-skip` — certified contract on the production prefix index

`-- GAP: No rewrite rule is registered for prefix/wildcard acceleration. The topic id`
`-- GAP: "col.fst-prefix-skip" is absent from `standardRegistry.rules` and from the`
`-- GAP: `Verification.topics` inventory, so no `Evidence` entry is emitted and no`
`-- GAP: statement below claims a registered rule.`

## What production actually implements (confirmed by reading the sources)

* `SummonDB.Storage.PackedIndex.TextOrder` / `TextOrder.seek`
  (`SummonDB/Storage/Packed/Adaptive.lean:48,57`) — the FST/trie-shaped term
  dictionary: one lexicographically sorted `Array (String × Nat)`. `seek`
  binary-searches a lower bound and then collects only the contiguous block of terms
  matching the prefix, restoring source order through `byId`
  (`SummonDB/Storage/Packed/Numeric.lean:129`).
* `stringRange` (`Adaptive.lean:76`) — consults a prepared `TextOrder`, otherwise
  *builds one on demand*. Because that build-on-demand branch exists, no cost claim is
  made here; only exactness is claimed.
* `adaptiveRows` (`Adaptive.lean:82`) — the dispatch site. It recognizes exactly the
  two `startsWith` predicate shapes of `Adaptive.lean:88-90`, and only under
  `RangeMode.cracking` (`RangeMode` is `auto | lanes | sliced | folded | blocks |
  cracking`, `Numeric.lean:87`).
  There is no `LIKE` or regex operator in `Pred`, so the topic's wildcard/regex forms
  have no production counterpart; the reachable counterpart is `SearchMetric.prefixes`
  / `SearchMetric.contains` (`SummonDB/IR/Relational/Search.lean`), whose semantics
  live in `SearchMetric.score` (`SummonDB/Semantics/Search.lean`).
* `SummonDB.Storage.Packed.filter` (`SummonDB/Storage/Packed.lean:27`) — the real
  consumer. It checks `selections`, then `keys`, then `fragments`, then
  `adaptiveRows`, and returns a value only paired with the certificate
  `out = rows.filter (test p)`, so the accelerator can never change the answer.
* `SummonDB.Storage.Packed.offer` / `Packed.ranked` (`Packed.lean:47,77`) route a
  `.tableFunctionScan (.search q t)` node into `PackedIndex.search`, so a
  `SearchMetric.prefixes` query reaches this dictionary through the real executor.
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
   [.scalar (.int 7)],
   [.scalar (.text "")]]

/-- The production prefix predicate shape recognized by `adaptiveRows`. -/
private def startsWithPred (pat : String) : Pred :=
  .eq (.call .startsWith (.col 0) (.lit (.scalar (.text pat)))) (.lit (.scalar (.bool true)))

/-- The second accepted operand order (`Adaptive.lean:89`). -/
private def flippedPred (pat : String) : Pred :=
  .eq (.lit (.scalar (.bool true))) (.call .startsWith (.col 0) (.lit (.scalar (.text pat))))

private def ordered : List TextOrder := [TextOrder.build 0 rows]

/-! ## 1. The dictionary content, written out literally -/

/-- Independent expected dictionary: text cells only (the NULL row and the integer
cell contribute no term), sorted lexicographically, duplicates retained so both row
ids of `"/v2/checkout"` stay in the term block. -/
set_option maxHeartbeats 2000000 in
theorem dictionary_shape :
    ((TextOrder.build 0 rows).terms.toList.map Prod.fst) =
      ["", "/V2/checkout", "/v10/checkout", "/v2/catalog", "/v2/checkout",
       "/v2/checkout", "/v2/checkout/orders", "/v2/checkouts"] ∧
    (TextOrder.build 0 rows).terms.size = 8 := by decide

/-- A prepared index is the only thing `stringRange` reads out of the list, so the
prepared list and the empty list agree for every prefix. -/
theorem prepared_equals_fallback (pat : String) :
    stringRange ordered 0 pat rows = stringRange [] 0 pat rows := rfl

/-! ## 2. Explicit expected tables for exact, empty and negative cases -/

set_option maxHeartbeats 4000000 in
/-- Hand-written production results. `"/v2/co"` keeps the duplicate `"/v2/checkout"`
rows, `""` keeps all eight text rows, `"/nope/"` keeps none, the empty table stays
empty, and the null/integer rows never appear. -/
theorem regression_prefix_tables :
    stringRange [] 0 "/v2/" rows =
      [[.scalar (.text "/v2/checkout/orders")], [.scalar (.text "/v2/catalog")],
       [.scalar (.text "/v2/checkout")], [.scalar (.text "/v2/checkout")],
       [.scalar (.text "/v2/checkouts")]] ∧
    stringRange [] 0 "/v2/co" rows =
      [[.scalar (.text "/v2/checkout/orders")], [.scalar (.text "/v2/checkout")],
       [.scalar (.text "/v2/checkout")]] ∧
    stringRange [] 0 "/v2/checkout" rows =
      [[.scalar (.text "/v2/checkout")], [.scalar (.text "/v2/checkout")]] ∧
    stringRange [] 0 "/v10/" rows = [[.scalar (.text "/v10/checkout")]] ∧
    stringRange [] 0 "/V2/" rows = [[.scalar (.text "/V2/checkout")]] ∧
    stringRange [] 0 "/nope/" rows = [] ∧
    (stringRange [] 0 "" rows).length = 8 ∧
    stringRange [] 0 "/v2/" [] = [] ∧
    stringRange [] 0 "" [] = [] := by decide

set_option maxHeartbeats 4000000 in
/-- The index agrees with the predicate itself on every recorded prefix, including the
case-sensitivity near miss `"/V2/"` and the sibling-prefix near misses `"/v10/"` and
`"/v2/checkouts"`. -/
theorem regression_index_agrees_with_predicate :
    [("/v2/", true), ("/v2/co", true), ("", true), ("/v2/checkout", true),
     ("/v2/checkouts", true), ("/nope/", false), ("/V2/", true),
     ("/v10/", true)].all (fun (pat, _) =>
      stringRange ordered 0 pat rows == stringRange [] 0 pat rows &&
      (stringRange [] 0 pat rows).all (fun r => test (startsWithPred pat) r) &&
      ((stringRange [] 0 pat rows).length ==
        (rows.filter (test (startsWithPred pat))).length)) = true := by decide

/-! ## 3. The real consumer: `Storage.Packed.filter` -/

private def packedWithIndex : Storage.Packed :=
  { text := .auto, numeric := .cracking, prefixes := ordered }

private def packedNoIndex : Storage.Packed := { text := .auto, numeric := .cracking }

#guard packedWithIndex.filter (startsWithPred "/v2/") rows =
  some (rows.filter (test (startsWithPred "/v2/")))
#guard packedWithIndex.filter (startsWithPred "/nope/") rows = some []
#guard packedWithIndex.filter (startsWithPred "") rows =
  some (rows.filter (test (startsWithPred "")))
-- The unindexed fallback answers identically: acceleration is never a correctness
-- dependency.
#guard packedNoIndex.filter (startsWithPred "/v2/") rows =
  some (rows.filter (test (startsWithPred "/v2/")))
-- Near miss: `RangeMode.auto` does not consult the dictionary for prefixes.
#guard (adaptiveRows .auto ordered [] (startsWithPred "/v2/") rows).isNone
-- Near miss: a non-prefix predicate on the same column.
#guard (adaptiveRows .cracking ordered [] (.gt (.col 0) (.lit (.int 3))) rows).isNone
-- Near miss: the prefix predicate applied to a different column than the index.
#guard (adaptiveRows .cracking ordered []
  (.eq (.call .startsWith (.col 1) (.lit (.scalar (.text "/v2/"))))
    (.lit (.scalar (.bool true)))) rows).isNone
-- The flipped operand order is recognized and returns the same table.
#guard adaptiveRows .cracking ordered [] (flippedPred "/v2/") rows =
  adaptiveRows .cracking ordered [] (startsWithPred "/v2/") rows
-- Empty data answers exactly, whether or not the index covers it.
#guard adaptiveRows .cracking [] [] (startsWithPred "/v2/") [] = some [] ∧
  (stringRange [] 0 "" []).length = 0

/-! ## 4. Search consumer: posting list and ranked ids -/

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
case-mismatched near miss `"/V2/"` returns only row 7, `"/v2/"` returns rows 0,1,3,4,5
(the empty-string row and the null/int rows never match), and `"/nope/"` returns
nothing. -/
theorem ranked_ids :
    (prefixQuery "/v2/checkout").ids rows = [3, 4] ∧
    (prefixQuery "/V2/").ids rows = [7] ∧
    (prefixQuery "/nope/").ids rows = [] ∧
    (prefixQuery "/v2/").ids rows = [0, 1, 3, 4, 5] := by decide

/-- An unsatisfiable residual is honoured on the ranked path too (positive control for
`PostingList.residual`). -/
theorem ranked_residual_honoured :
    ({ prefixQuery "/v2/" with residual := .const false } : SearchQuery).ids rows = [] := by
  decide

/-! ## 5. The optimizer does not rewrite the plan: identity selection and exact
execution with repeated roots and a shared consumer -/

private def sources : Schemas := fun _ => some [.text]

/-- Roots `[0, 1, 0, 2]`: root 0 repeats at position 2, node 3 consumes node 0, and
node 2 is the shared scan behind both prefix filter branches. -/
private def plan : MultiRoot :=
  ⟨[.filter (startsWithPred "/v2/") 2, .filter (startsWithPred "/v10/") 2,
    .scan "logs", .filter (startsWithPred "/v2/co") 0], [0, 1, 0, 2]⟩

private def data : DB := fun name => if name == "logs" then rows else []

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100 }, registry := Registry.create [] (by decide) }

private def request (strategy : Strategy) : OptimizationRequest :=
  { plan := plan, sources, strategy }

/-- The plan is unchanged by the empty-registry optimizer, its modeled price equals the
baseline price, and execution reproduces the logical evaluation. This is the negative
boundary for the topic: nothing in `standardRegistry` rewrites or accelerates this
plan, so no cheaper plan is claimed. -/
theorem optimizer_preserves_eval :
    ∀ (strategy : Strategy) (r : OptimizationResult opt (request strategy)),
      r.plan = plan ∧
      r.cost = opt.objective plan ∧
      r.execute data {} = plan.eval data ∧
      r.plan.validate sources = plan.validate sources := by
  intro strategy r
  have hsound : r.plan = plan := r.sound.eq_of_valid r.valid
  refine ⟨hsound, by rw [OptimizationResult.priced, hsound], ?_, ?_⟩
  · rw [r.execute_correct data {}, hsound]
  · rw [OptimizationResult.typed, hsound]

set_option maxHeartbeats 4000000 in
/-- Independent hand-written expected tables at each root, preserving root count,
root order, and the repeated root 0. -/
theorem regression_plan_roots :
    plan.eval data =
      [[[.scalar (.text "/v2/checkout/orders")], [.scalar (.text "/v2/catalog")],
        [.scalar (.text "/v2/checkout")], [.scalar (.text "/v2/checkout")],
        [.scalar (.text "/v2/checkouts")]],
       [[.scalar (.text "/v10/checkout")]],
       [[.scalar (.text "/v2/checkout/orders")], [.scalar (.text "/v2/catalog")],
        [.scalar (.text "/v2/checkout")], [.scalar (.text "/v2/checkout")],
        [.scalar (.text "/v2/checkouts")]],
       [[.scalar (.text "/v2/checkout/orders")], [.scalar (.text "/v2/checkout")],
        [.scalar (.text "/v2/checkout")]]] := by decide

set_option maxHeartbeats 2000000 in
theorem plan_validates :
    plan.validate sources = some [.text, .text, .text, .text] := by decide

/-- Repeated roots keep their data and their schema under every strategy; the cost
matches the baseline objective exactly and no cheaper plan is claimed. -/
private def check (strategy : Strategy) : Bool := Id.run do
  let some r := opt.optimize (request strategy) | return false
  return r.plan == plan &&
    r.cost == opt.objective plan &&
    r.execute data {} == plan.eval data &&
    r.plan.validate sources == some [.text, .text, .text, .text] &&
    r.execute data {} ==
      [[[.scalar (.text "/v2/checkout/orders")], [.scalar (.text "/v2/catalog")],
        [.scalar (.text "/v2/checkout")], [.scalar (.text "/v2/checkout")],
        [.scalar (.text "/v2/checkouts")]],
       [[.scalar (.text "/v10/checkout")]],
       [[.scalar (.text "/v2/checkout/orders")], [.scalar (.text "/v2/catalog")],
        [.scalar (.text "/v2/checkout")], [.scalar (.text "/v2/checkout")],
        [.scalar (.text "/v2/checkouts")]],
       [[.scalar (.text "/v2/checkout/orders")], [.scalar (.text "/v2/checkout")],
        [.scalar (.text "/v2/checkout")]]]

#guard check .exact
#guard check (.bounded 1)
#guard check (.hep 1)

/-! ## 6. The search node reaches this dictionary through the real executor -/

/-- A `prefixes` search node evaluated by `Node.exec` delivers exactly `q.ids` as row
ids, the same contract the ranked packed path discharges. -/
theorem search_node_ids :
    (Node.tableFunctionScan (.search (prefixQuery "/v2/checkout") rows)).exec data
        (fun _ => []) =
      SearchQuery.asRows ((prefixQuery "/v2/checkout").ids rows) ∧
    (Node.tableFunctionScan (.search (prefixQuery "/nope/") rows)).exec data
        (fun _ => []) = [] := by decide

end SummonDB.Tests.Coverage.ColFstPrefixSkip
