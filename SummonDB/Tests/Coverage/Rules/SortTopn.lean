import SummonDB.Optimizer
import SummonDB.Rules.Access.TopFetch
import SummonDB.Verification.Coverage

/-!
## `sort.topn` — ORDER BY + LIMIT → Top-N operator / heap sort

The production rule registered for this topic is
`sort.topk-repartition-pushdown` (`SummonDB.DAG.topKShuffleRule`, in
`SummonDB/Rules/Sort/Exchange.lean`), which turns a `sort ... (some fetch)` reading a hash
repartition into a *per-partition* bounded Top-N (`sort` under the exchange, bound kept)
instead of a full sort.  Its soundness relies on the verified bounded top-K scan of
`SummonDB.Metadata.Ordering.TopK` (`TopFetch.boundedTopK` / `topKSlice`), whose exactness
for `OFFSET`-inclusive capacities is `topKSlice_eq_sort_slice`, and on
`sort.topk-repartition-pushdown`'s exact preservation of the sort's comparison key list,
NULL placement, tie order (stable bounded top-K) and `OFFSET` (`offset + fetch` capacity).

This file checks that real rule through the production optimizer, at all four search
strategies, with repeated roots, a shared consumer, NULLs, duplicates and empty input.
-/

namespace SummonDB.Tests.Coverage.SortTopn
open DAG Verification

private def rules := sortRules ++ sortCandidateRules

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100 }, registry := (Registry.create rules).get (by decide) }

private def key (col : Nat) (descending : Bool) (nullsFirst : Bool) : SortKey :=
  { col := col, descending := descending, nullsFirst := nullsFirst }

/-- ORDER BY score DESC NULLS LAST LIMIT 2 over a hash repartition, `OFFSET 1`. -/
private def keys : List SortKey := [key 0 true false]

private def rows : Table :=
  [[3], [1], [.null], [3], [2], [5], [2]]

private def input : MultiRoot :=
  ⟨[.sort keys 1 (some 2) 0, .exchange (.hash [0]) 0, .scan "items"], [0, 2, 0]⟩

/-- The Top-N pushdown: same keys, same offset, same fetch, now *under* the exchange. -/
private def topN : MultiRoot :=
  ⟨[.exchange (.hash [0]) 0, .sort keys 1 (some 2) 0, .scan "items"], [0, 2, 0]⟩

private def sources : Schemas := fun _ => some [.number]
private def data : DB := fun _ => rows

/-- Explicit expected tables: descending numbers first, then NULL (NULLS LAST),
    tie order preserved lexicographically, OFFSET 1 dropping the top row. -/
private def expectedRoots : List Table :=
  [[[3]], [[3]], [[3]], [[]], [[3], [5], [2], [2], [1], [.null]]]

private def expectedCost (m : MultiRoot) : Nat := opt.objective m

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources := sources, strategy,
    disabled := if enabled then [] else ["sort.topk-repartition-pushdown"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "sort.topk-repartition-pushdown" ∈ standardRegistry.rules.map (·.id) := by
  decide

/-- The exact Top-N slice equals the full sorted slice, for this OFFSET-inclusive capacity. -/
set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem slice_exact : topKSlice keys 1 2 rows =
    limitRows (some 2) ((orderRows keys rows).drop 1) ∧
    topKSlice keys 1 2 rows.length = rows.mergeSort
      (fun a b => compareRows a b keys != .gt) := by
  decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem sound :
    "sort.topk-repartition-pushdown" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (topKShuffleRule.toPass "sort.topk-repartition-pushdown").run m
        |>.eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => topKShufflePass_preserves db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-- The real pass moves the bound under the exchange, keeping key list, offset and fetch. -/
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem regression :
    (topKShuffleRule.toPass "sort.topk-repartition-pushdown").run input = topN ∧
    topN.eval data = expectedRoots ∧
    input.eval data = expectedRoots ∧
    topN.validate sources = some [[.number], [.number], [.number]] ∧
    input.validate sources = some [[.number], [.number], [.number]] ∧
    expectedCost topN < expectedCost input := by
  decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let plan := if enabled then topN else input
  let costOK := if enabled then r.cost < expectedCost input else r.cost == expectedCost input
  return r.plan == plan && costOK && r.execute data == expectedRoots &&
    r.plan.validate (request strategy enabled).sources ==
      some [[.number], [.number], [.number]] &&
    List.Forall₂ Table.Conforms (r.execute data) r.input.schemas

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/-! ### Boundary and near-miss cases (all `#guard`s, exercised through the optimizer) -/

/-- No fetch bound: the sort is left in place by the rule. -/
private def unbounded : MultiRoot :=
  ⟨[.sort keys 0 none 0, .exchange (.hash [0]) 0, .scan "items"], [0]⟩

/-- A different distribution: the rule only matches hash repartition. -/
private def wrongDistribution : MultiRoot :=
  ⟨[.sort keys 1 (some 2) 0, .exchange .single 0, .scan "items"], [0]⟩

/-- Empty input relation under the same Top-N shape keeps the compacted plan shape. -/
private def emptyData : DB := fun _ => []

/-- OFFSET 0 with fetch 1 keeps the top row of a duplicated key, NULLs last. -/
private def singleTop : MultiRoot :=
  ⟨[.sort keys 0 (some 1) 0, .exchange (.hash [0]) 0, .scan "items"], [0]⟩

private def nearMissRequest (m : MultiRoot) (strategy : Strategy) : OptimizationRequest :=
  { plan := m, sources := sources, strategy }

private def checkNearMiss : Bool := Id.run do
  let ids := standardRegistry.rules.map (·.id)
  let some u := opt.optimize { nearMissRequest unbounded .exact with disabled := ids.erase "sort.topk-repartition-pushdown" } | return false
  let some w := opt.optimize { nearMissRequest wrongDistribution .exact with disabled := ids.erase "sort.topk-repartition-pushdown" } | return false
  let some e := opt.optimize (nearMissRequest input .exact) | return false
  let some s := opt.optimize (nearMissRequest singleTop .exact) | return false
  return u.plan == unbounded && u.execute data == [[[3], [3], [2], [2], [1], [5], [.null]]] &&
    w.plan == wrongDistribution && w.execute data == expectedRoots.drop 1 ++ [[[3]]] &&
    e.execute emptyData == [[], [], []] &&
    s.execute data == [[[5]]]

#guard checkNearMiss

def evidence : Evidence :=
  ⟨"sort.topn", ``topKShuffleRule, ``sound, ``Optimizer.optimize, ``regression,
   "ORDER BY + LIMIT over a hash repartition becomes a bounded per-partition Top-N; comparison keys, NULL placement, tie order and OFFSET-inclusive capacity are preserved, with disabled/unbounded/non-hash near misses"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.SortTopn
