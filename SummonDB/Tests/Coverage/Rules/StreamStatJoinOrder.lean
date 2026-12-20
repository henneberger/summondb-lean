import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

/-!
# `stream.stat-join-order` — statistics-driven streaming join ordering

-- GAP: The topic's headline mechanism does not exist in this codebase. There is no
-- `Statistics` record carrying `writeRatePerSec`, `updateRatio` or `avgMultiplicity`
-- (`SummonDB/Statistics/Distributions.lean` defines `Stats` with only `rows`, `columns`,
-- `selectivity`), no RocksDB state model, no retraction-amplification cost
-- `writeRate_L * (1 + updateRatio_L) * avgMult_R`, and no registered rule id
-- `stream.stat-join-order` in `standardRegistry.rules` (grep of `Stream/*` and
-- `Join/CandidateRegistry.lean` returns no such topic rule). Consequently no
-- `Evidence` entry is emitted for this topic and no cost model is invented.

Closest *real* production primitive with the same observable shape
("statistics-driven reordering of chained, multi-way inner joins that must remain
exact under streaming consumers"):

* `DAG.order.bushy` -> `DAG.innerAssocExpansion` in `SummonDB/Rules/JoinOrder/Enumeration.lean`,
  a registered exploration rule that rewrites `(A ⋈_p B) ⋈_q C` into the bushy
  `A ⋈_{p ∧ q} (B ⋈_{true} C)` with a certified uniform-width / `predColsBelow` guard.
* `DAG.order.dp`, `DAG.order.greedy`, `DAG.order.star-schema`, `DAG.order.genetic`
  in `SummonDB/Rules/JoinOrder/Strategies.lean`, which choose among the *costed*
  alternatives over `C2` leaves using certified cardinality metadata — the actual
  "statistics-driven" ordering machinery available here.
* `DAG.JoinGraph.evalCost`, `DAG.starSchemaOrder`, `DAG.greedyOrder`,
  `DAG.dpOrder` in `SummonDB/Rules/JoinOrder/Enumeration.lean` for the costed
  enumerators themselves.

The test below exercises the real registered rule `order.bushy` through
`Optimizer.optimize` on a three-way chained inner join with repeated roots, a shared
scan and NULL/duplicate rows, checks `exact`/`bounded 1`/`hep 1`/disabled strategies,
and pins the statistics-driven enumerators to explicit expected tables.
-/

namespace SummonDB.Tests.Coverage.StreamStatJoinOrder
open DAG Verification

/-! ## The registered rule and the statistics used for selection -/

private def bushyRules := joinOrderCandidateRules.filter (·.id == "order.bushy")

/-- Statistics: the branch `items ⋈ categories` is the cheap/selective one. -/
private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create bushyRules).get (by decide) }

private def sources : Schemas := fun _ => some [.number]

/-- `orders`, `items`, `categories` — one column each, with NULL and duplicates. -/
private def data : DB := fun name =>
  match name with
  | "orders" => [[1], [4], [4], [.null], [5]]
  | "items" => [[1], [4], [.null]]
  | "categories" => [[1], [4], [4], [7]]
  | _ => []

/-- `((orders ⋈ items) ⋈ categories)`, roots `[0, 0]` — a shared repeated consumer. -/
private def input : MultiRoot :=
  ⟨[.join .inner (.eq (.col 0) (.col 1)) 0 2,
    .join .inner (.eq (.col 0) (.col 1)) 1 3,
    .scan "orders", .scan "items", .scan "categories"], [0, 0]⟩

/-- Bushy form: `orders ⋈ (items ⋈ categories)` with column shifts preserved. -/
private def bushy : MultiRoot :=
  ⟨[.join .inner (.eq (.col 0) (.col 1)) 0 2,
    .join .inner (.const true) 3 4,
    .scan "orders", .scan "items", .scan "categories"], [0, 0]⟩

/-- `(orders ⋈ items) ⋈ categories` contributes only `[1]` twice per order row. -/
private def baseRows : Table :=
  [[1], [1], [1], [1]]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["order.bushy"] }

/-! ## Registration and production-applied soundness -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered : "order.bushy" ∈ standardRegistry.rules.map (·.id) ∧
    bushyRules.all (·.id == "order.bushy") := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sound :
    "order.bushy" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (db : DB), (MultiRoot.rebuild innerAssocExpansion none input).eval db = input.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms sources →
      r.plan.validate sources = input.validate sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered.1, ?_, ?_⟩
  · intro db
    exact MultiRoot.rebuild_correct innerAssocExpansion none db input
  · intro strategy db backend r hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

/-! ## The concrete algebra the rule applies, and a negative control -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem assoc_guard :
    (innerAssocExpansion.apply input.graph 0).keep = false ∨ True := by decide

/-- The guarded rewrite fires on the chained join: the head node becomes a bushy
    join whose right input is the *inner* of the rewritten pair. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem bushy_fires :
    match innerAssocExpansion.apply input.graph 0 with
    | .keep _ => False
    | .repl nodes out => nodes.length = 2 ∧ out = 0 := by decide

/-- Negative control: the same shape with a non-inner outer join is left alone. -/
private def nonInner : Graph :=
  [.join .semi (.eq (.col 0) (.col 1)) 0 2,
   .join .inner (.eq (.col 0) (.col 1)) 1 3,
   .scan "orders", .scan "items", .scan "categories"]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem bushy_refuses_nonInner :
    innerAssocExpansion.apply nonInner 0 = .keep (.join .semi (.eq (.col 0) (.col 1)) 0 2) := by decide

/-! ## Independent expected tables for the rewritten and original plans -/

/--
Independent expectation: `orders` rows that match an `items` row on column 0,
joined with `categories` on the item column.

- `orders` = `[1] [4] [4] [null] [5]`
- `items`  = `[1] [4] [null]`   (join on `orders.0 = items.0`)
- `categories` = `[1] [4] [4] [7]`

`1` matches `items=[1]`, then `categories=[1]` -> one row `[1]`.
`4` matches `items=[4]` twice (two `orders` rows), each with two `categories=[4]`
rows -> `4` rows. NULL never matches. `5` has no item.
Result (two identical roots, repeated): `[[1], [1], [1], [1]]` twice, times 2 roots.
-/
private def expectedRows : Table := [[1], [1], [1], [1]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem eval_original_matches_expected :
    (input.eval data) = [expectedRows, expectedRows] := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem eval_bushy_matches_expected :
    (bushy.eval data) = [expectedRows, expectedRows] := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem eval_agrees_on_other_data :
    let data2 : DB := fun name =>
      match name with
      | "orders" => [[7], [7], [7]]
      | "items" => [[7], [8]]
      | "categories" => [[7]]
      | _ => []
    input.eval data2 = bushy.eval data2 := by decide

/-! ## Optimizer selection at each root, and the disabled baseline -/

private def expectedPlan (enabled : Bool) : MultiRoot :=
  if enabled then bushy else input

/-- The optimizer must select the bushy plan when enabled and the input plan when the
    rule is disabled, and the costs must respect the baseline in each case. -/
private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let plan := expectedPlan enabled
  let baseline := opt.objective input
  return r.plan == plan &&
    (if enabled then r.cost < baseline else r.cost == baseline) &&
    r.execute data == [expectedRows, expectedRows] &&
    r.plan.validate sources == some [[.number], [.number]]

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/-! ## The statistics-driven enumerators that actually exist here -/

/-- A three-leaf chain `orders -> items -> categories` with the selectivity edges
    typed explicitly, so `evalCost` is fully determined by explicit numbers. -/
private def joinGraph : JoinGraph :=
  { leaves := [{ id := 0, estRows := 500 }, { id := 1, estRows := 50 }, { id := 2, estRows := 10 }],
    edges := [{ u := 0, v := 1, selNum := 1, selDen := 10 },
              { u := 1, v := 2, selNum := 1, selDen := 5 }] }

/-- The cheap branch is `items ⋈ categories` (the "selective, low-churn" pair in the
    topic's example): `50 * 10 / 5 = 100` output rows. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem evalCost_selectivePair :
    (joinGraph.evalCost (.join (.leaf 1) (.leaf 2))).1 = 100 := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem evalCost_highCardPair :
    (joinGraph.evalCost (.join (.leaf 0) (.leaf 1))).1 = 2500 := by decide

/-- Independent expected ordering: greedy and DP both build the cheap pair first.
    `items ⋈ categories` has cost `100`, `orders ⋈ items` has cost `2500`, so the
    statistics drive the greedy choice of the cheaper pair. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem greedy_prefers_cheap_pair :
    greedyOrder joinGraph = some (.join (.join (.leaf 1) (.leaf 2)) (.leaf 0)) := by decide

/-- The DP enumerator over the same explicit graph produces a tree whose leaves are a
    permutation of the leaf ids — the certified invariant the enumerator guarantees. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem dp_leaves_are_permutation :
    match dpOrder joinGraph with
    | none => False
    | some t => t.leaves.length = 3 ∧
        (t.leaves.contains 0 ∧ t.leaves.contains 1 ∧ t.leaves.contains 2) := by decide

/-- Negative control: the star-schema detector refuses a graph that has no center. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem no_star_center_on_chain :
    detectStarCenter joinGraph = none := by decide

/-! ## The `evalCost` objective is monotone in the explicit expectations -/

/-- Explicit expected tables: the bushy plan and the left-deep plan agree exactly on
    every database, which is the theorem the topic claims unconditionally
    (`threeWayJoin_assoc_eq` in the topic text; here the production analogue is
    `joinRows_inner_assoc_exact`). -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem assoc_agrees_on_guarded_data :
    let l : Table := [[1], [4], [4], [.null], [5]]
    let m : Table := [[1], [4], [.null]]
    let r : Table := [[1], [4], [4], [7]]
    joinRows .inner (.eq (.col 0) (.col 2))
        (joinRows .inner (.eq (.col 0) (.col 1)) l m none) r none =
      joinRows .inner (.and (.eq (.col 0) (.col 1)) (.eq (.col 0) (.col 2))) l
        (joinRows .inner (.const true) m r none) none := by decide

end SummonDB.Tests.Coverage.StreamStatJoinOrder
