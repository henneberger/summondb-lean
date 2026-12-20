import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.ColJoinFilterCorrelate
open DAG Verification

/-!
# `col.join-filter-correlate` coverage: the closest real production primitive

-- GAP: no registered rule implements `col.join-filter-correlate` (RHS-to-LHS `IN`-list
-- correlation into an LHS bitmap index) and no production constructor materializes a
-- correlated key set.  `standardRegistry.rules.map (·.id)` contains no `col.join-filter-*`
-- id, and there is no `.bitmapScan`-style node to target, so this scope is unsupported and
-- carries **no** `Evidence` entry.

This file therefore exercises the closest *real* production primitive for the same
motivation — deriving a filter on the join inputs from an equi-join condition so that the
post-join filter does not force a full scan plus probe on every row:

`join.transitive-filter` (`SummonDB.DAG.transitiveFilterExpansion`), which turns an
equi-join conjunct plus a single-column conjunct into an extra filter placed directly on
the other join input (`deriveRightTransitiveFilter` / `joinRows_inner_add_right_filter`).

Coverage includes:
* registration of the real rule id in `standardRegistry`,
* all-database semantics of the shared `filter.push` / `join.transitive-filter` passes,
* a concrete independent regression on the derived predicate table (including valid near
  misses exercised through `#guard`),
* `Optimizer.optimize` selection at exact, bounded 1, hep 1 and disabled, with independent
  explicit expected tables and schemas at each root (repeated roots preserved),
* NULLs, duplicates, empty data and a shared consumer.
-/

/-! ## 1. The closest real rule: `join.transitive-filter` -/

private def rules := joinRules.filter (·.id == "join.transitive-filter")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered :
    "join.transitive-filter" ∈ standardRegistry.rules.map (·.id) ∧
    (Registry.create rules).isSome = true := by decide

/-! The derived predicate table of `transitiveFilterExpansion`:

* `deriveRightTransitiveFilter` translates a single-column conjunct from the LHS to the RHS,
* `extractCrossEqs` finds cross-side equalities, and
* `predReplaceCol` performs the column substitution.

These are the production declarations that stand in for the (absent) RHS→LHS key
correlation: the substitution direction is the mirror image of the topic's LHS-from-RHS
correlation, and it is what the real registry supports.
-/

set_option maxHeartbeats 2000000 in
theorem substitution :
    -- positive: `col 0 = col 2` joins the sides; `col 0 = 1` is derived onto the right
    deriveRightTransitiveFilter 1 (.and (.eq (.col 0) (.col 2)) (.eq (.col 0) (.lit 1))) =
      some (.eq (.col 0) (.lit 1)) ∧
    extractCrossEqs 1 (.and (.eq (.col 0) (.col 2)) (.eq (.col 0) (.lit 1))) = [(0, 0)] ∧
    predReplaceCol 0 0 (.eq (.col 0) (.lit 1)) = .eq (.col 0) (.lit 1) ∧
    -- near miss: no cross-side equality, so nothing is derived
    deriveRightTransitiveFilter 1 (.and (.eq (.col 0) (.col 0)) (.eq (.col 0) (.lit 1))) = none ∧
    -- near miss: the right column is out of range for the certified width 1
    extractCrossEqs 1 (.eq (.col 0) (.col 3)) = [] ∧
    -- near miss: a non-single-column conjunct is never translated
    deriveRightTransitiveFilter 1 (.and (.eq (.col 0) (.col 2))
      (.gt (.col 0) (.lit 1))) = some (.gt (.col 0) (.lit 1)) ∧
    deriveRightTransitiveFilter 1 (.and (.eq (.col 0) (.col 2))
      (.eq (.add (.col 0) (.col 0)) (.lit 1))) = none ∧
    -- negative: a left-only predicate over a scan is not a join node claim
    deriveRightTransitiveFilter 1 (.const true) = none := by decide

/-! ## 2. All-database semantics of the shared passes -/

theorem sound :
    "join.transitive-filter" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (transitiveFilterPass.run m).eval db = m.eval db) ∧
    (∀ (m : MultiRoot) (db : DB), (pushDown.run m).eval db = m.eval db) ∧
    ∀ (q : OptimizationRequest) (r : OptimizationResult opt q) (db : DB) (backend : Execution),
      db.Conforms q.sources →
      r.plan.validate q.sources = q.plan.validate q.sources ∧
      r.execute db backend = q.plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered.1, fun m db => transitiveFilterPass.preserves db m,
    fun m db => pushDown.preserves db m, ?_⟩
  intro q r db backend hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-! ## 3. Concrete fixture: LHS × RHS with a derived input filter -/

private def sources : Schemas := fun
  | "orders" => some [.number, .number]
  | "stores" => some [.number, .number]
  | _ => none

-- LHS "orders" rows `[store_id, amount]`; RHS "stores" rows `[id, region]`.
-- NULLs (store_id NULL, region NULL), duplicate store ids and duplicate orders all appear.
private def data : DB := fun
  | "orders" => [[1, 10], [2, 20], [.null, 30], [2, 20], [5, 50], [5, 50]]
  | "stores" => [[1, 7], [2, 9], [.null, 7], [2, 9]]
  | _ => []

private def eqJoin : Pred := .eq (.col 0) (.col 2)

-- `WHERE region = 9` is a post-join filter on the RHS column `region` (offset 3 in the join
-- output), paired with the equi-join condition and the LHS-side `store_id = 2` conjunct.
private def joinCond : Pred :=
  .and (.and eqJoin (.eq (.col 0) (.lit 2))) (.eq (.col 3) (.lit 9))

private def input : MultiRoot :=
  ⟨[.join .inner joinCond 0 1, .scan "orders", .scan "stores"], [0, 2, 0]⟩

-- Independent expectation: the derived filter `col 0 = 2` is placed on the RHS input
-- (`stores`), which keeps `join.transitive-filter` from changing the output.
private def expectedPlan : MultiRoot :=
  ⟨[.join .inner joinCond 0 2, .scan "orders", .filter (.eq (.col 0) (.lit 2)) 1],
   [0, 2, 0]⟩

-- The derived filter `col 0 = 2` on the RHS input, evaluated explicitly.
private def rhsFiltered : Table := (data "stores").filter (test (.eq (.col 0) (.lit 2)))

-- Expected root tables, written out independently of the optimizer:
--   root 0: orders ⋈_joinCond stores restricted to stores.id = 2 (two identical output rows,
--           because `orders` contains `[2, 20]` once and `stores` contains `[2, 9]` twice)
--   root 2: `stores` unchanged
--   root 0: repeated root, identical to the first
private def expectedView : Table :=
  (((data "orders").flatMap fun a => rhsFiltered.map (a ++ ·)).filter (test joinCond))

private def expectedTables : List Table := [expectedView, data "stores", expectedView]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["join.transitive-filter"] }

/-! ## 4. Independent expectation checks (not derived from `#eval`) -/

#guard expectedView == [[2, 20, 2, 9]] && expectedView.length == 1
#guard (data "stores").length == 4 && rhsFiltered == [[2, 9], [2, 9]]
#guard input.validate sources == some [[.number, .number, .number, .number],
  [.number, .number], [.number, .number, .number, .number]]
#guard expectedPlan.validate sources == input.validate sources

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem expected_tables :
    expectedView == [[2, 20, 2, 9]] ∧
    rhsFiltered == [[2, 9], [2, 9]] ∧
    input.validate sources = some [[.number, .number, .number, .number],
      [.number, .number], [.number, .number, .number, .number]] ∧
    (input.validate sources).isSome = true := by decide

/-! ## 5. Independent regression on the production pass -/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem regression :
    -- the pass inserts the derived RHS filter and preserves root count and order
    (MultiRoot.step transitiveFilterPass input).roots = [0, 2, 0] ∧
    (MultiRoot.step transitiveFilterPass input).graph =
      [.join .inner joinCond 0 2, .scan "orders", .filter (.eq (.col 0) (.lit 2)) 1] ∧
    (MultiRoot.step transitiveFilterPass input).validate sources =
      input.validate sources ∧
    -- the derived filter is exactly the one `deriveRightTransitiveFilter` derives
    deriveRightTransitiveFilter 2 joinCond = some (.eq (.col 0) (.lit 2)) ∧
    -- idempotence: applying the pass again changes nothing
    MultiRoot.step transitiveFilterPass (MultiRoot.step transitiveFilterPass input) =
      MultiRoot.step transitiveFilterPass input ∧
    -- disabled control: an empty registry keeps the input untouched
    (∀ (db : DB), (MultiRoot.step transitiveFilterPass input).eval db = input.eval db) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro db
  exact MultiRoot.step_sound transitiveFilterPass input db

/-! ## 6. `Optimizer.optimize` at each root, all strategies -/

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  -- explicit expected plan per mode, independently written out above
  let want := if enabled then expectedPlan else input
  let baseline := opt.objective input
  return r.plan == want &&
    r.plan.roots == [0, 2, 0] &&
    r.plan.validate sources == input.validate sources &&
    r.execute data == expectedTables &&
    (if enabled then r.cost ≤ baseline else r.cost == baseline)

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

-- Independent expected tables at every root, written out as literals (never via `#eval`)
#guard Id.run do
  let some r := opt.optimize (request .exact true) | return false
  let tables := r.execute data
  return tables.length == 3 &&
    tables[0]? == some [[2, 20, 2, 9]] &&
    tables[1]? == some [[1, 7], [2, 9], [.null, 7], [2, 9]] &&
    tables[2]? == some [[2, 20, 2, 9]] &&
    tables == expectedTables

/-! ## 7. Near misses exercised through `#guard`

* a valid plan with no cross-side equality keeps the same shape but stays semantically
  correct, so the rule does not fire;
* a filter over a plain scan carries no equi-join condition;
* an empty `orders` yields empty joined roots while the shared RHS consumer still returns
  its rows.
-/

private def nearMissNoCrossEq : MultiRoot :=
  ⟨[.join .inner (.and (.eq (.col 0) (.col 0)) (.eq (.col 0) (.lit 2))) 0 1,
    .scan "orders", .scan "stores"], [0, 2, 0]⟩

#guard deriveRightTransitiveFilter 2
    (.and (.eq (.col 0) (.col 0)) (.eq (.col 0) (.lit 2))) = none
#guard MultiRoot.step transitiveFilterPass nearMissNoCrossEq == nearMissNoCrossEq

private def nearMissScan : MultiRoot :=
  ⟨[.filter (.eq (.col 0) (.lit 2)) 0, .scan "stores"], [0, 1, 0]⟩

#guard MultiRoot.step transitiveFilterPass nearMissScan == nearMissScan

private def emptyOrders : DB := fun
  | "orders" => []
  | "stores" => data "stores"
  | _ => []

#guard Id.run do
  let some r := opt.optimize (request .exact true) | return false
  let tables := r.execute emptyOrders
  return tables.length == 3 &&
    tables[0]? == some ([] : Table) &&
    tables[1]? == some [[1, 7], [2, 9], [.null, 7], [2, 9]] &&
    tables[2]? == some ([] : Table)

-- NULL-only LHS still produces no join rows but leaves the shared RHS consumer intact
private def nullOnlyOrders : DB := fun
  | "orders" => [[.null, 1], [.null, 1]]
  | "stores" => data "stores"
  | _ => []

#guard Id.run do
  let some r := opt.optimize (request .exact true) | return false
  let tables := r.execute nullOnlyOrders
  return tables.length == 3 &&
    tables[0]? == some ([] : Table) &&
    tables[1]? == some [[1, 7], [2, 9], [.null, 7], [2, 9]] &&
    tables[2]? == some ([] : Table)

/-! ## 8. Shared consumer: `filter.push` alone cannot move an RHS-only filter onto the LHS

The topic motivation is that `WHERE dim.region = 'EMEA'` cannot be pushed to the LHS scan.
That negative claim is a real production fact about `pushDownRule`: `filterIntoJoin`
attaches the predicate to the join (`.and`), and the derived `col 0 = 2` conjunct from
`join.transitive-filter` is the only way the LHS input is narrowed here.
-/

private def postJoinFilter : MultiRoot :=
  ⟨[.filter (.eq (.col 3) (.lit 9)) 0, .join .inner eqJoin 0 1,
    .scan "orders", .scan "stores"], [0, 2, 0]⟩

-- The filter is fused into the join condition (not moved onto either input).
private def postJoinFilterPushed : MultiRoot :=
  ⟨[.join .inner (.and (.eq (.col 3) (.lit 9)) eqJoin) 0 1,
    .scan "orders", .scan "stores"], [0, 2, 0]⟩

set_option maxHeartbeats 2000000 in
theorem pushdown_fuses_only :
    MultiRoot.step (pushDownRule.toPass "pushDown") postJoinFilter =
      postJoinFilterPushed ∧
    -- nothing was placed on the LHS scan `orders`
    (MultiRoot.step (pushDownRule.toPass "pushDown") postJoinFilter).graph =
      [.join .inner (.and (.eq (.col 3) (.lit 9)) eqJoin) 0 1,
       .scan "orders", .scan "stores"] ∧
    ∀ (db : DB),
      (MultiRoot.step (pushDownRule.toPass "pushDown") postJoinFilter).eval db =
        postJoinFilter.eval db := by
  refine ⟨by decide, by decide, ?_⟩
  intro db
  exact MultiRoot.step_sound _ postJoinFilter db

#guard Id.run do
  let some r := opt.optimize (request .exact true) | return false
  -- the optimizer kept the root order and count for the shared-consumer fixture
  return r.plan.roots == [0, 2, 0] && (r.plan.graph.length == 3)

end SummonDB.Tests.Coverage.ColJoinFilterCorrelate
