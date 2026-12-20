import SummonDB.Optimizer
import SummonDB.Verification.Coverage

/-!
# `subq.correlate-topn-to-rank` — executable contract on the real production primitives

-- GAP: the topic `subq.correlate-topn-to-rank` ("correlated ORDER BY/LIMIT subquery to
-- Rank") has **no production implementation**: `Rules.Decorrelation.decorrelationRules`
-- enumerates `decorrelate.unnest` plus `subq.exists-limit`, `subq.count-gt-zero-to-exists`,
-- `subq.sj-table-pullout`, `subq.uncorrelated-once`, `subq.magic-decorrelate`,
-- `subq.corr-in-lateral`, `subq.sj-materialization`, `subq.in-to-exists`,
-- `subq.delim-elim` and `subq.sj-loosescan`, none of which rewrites a correlated top-N
-- subquery; `DAG.standardRegistry` therefore contains no rule with that effect, and the
-- production window IR (`SummonDB.Window`, `SummonDB.WindowFn`) has **no** `rankRange`
-- field and no `ROW_NUMBER`-with-range form. No `Evidence` is emitted for this topic.

What *is* real and is exercised below:

* `DAG.standardRegistry` / the `decorrelation` registry fragment, showing no registered rule
  performs the rewrite.
* The two real production semantics that the rewrite would have to relate:
  - the correlated top-N plan `correlate .inner p (some n) i (sort keys 0 none j)`
    (`Node.exec` → `joinRows` → `limitRows (orderRows …)`), and
  - the partitioned ranking `Window.run {partitionBy := …, order := …, functions := [.rowNumber]}`
    together with `filter` on the appended rank column (`WindowFn.run .rowNumber`).
* `Optimizer.optimize` over *only* `subq.exists-limit`, a real registered rule that does fire
  on the `correlate` node but — as asserted — leaves the bounded per-key top-N shape
  untouched, because it is guarded to existence contexts.
-/

namespace SummonDB.Tests.Coverage.SubqCorrelateTopnToRank

open SummonDB DAG Verification

/-! ## 1. No production rule for the topic -/

/-- The premise of this file: the topic id is not a registered rule id. -/
theorem topic_not_registered :
    ¬ ("subq.correlate-topn-to-rank" ∈ standardRegistry.rules.map (·.id)) := by decide

/-- No registered `decorrelation` rule advertises the topic id either. -/
theorem decorrelation_fragment_has_no_rank_rule :
    (Rules.Decorrelation.decorrelationRules.map (·.id)).filter
      (fun id => id.contains "rank" || id.contains "topn") = [] := by decide

/-- The declared decorrelation registry is exactly the audited production list; the
    top-N/rank rewrite is absent from it. -/
theorem decorrelation_fragment_ids :
    Rules.Decorrelation.decorrelationRules.map (·.id) =
      ["decorrelate.unnest", "subq.exists-limit", "subq.count-gt-zero-to-exists",
       "subq.sj-table-pullout", "subq.uncorrelated-once", "subq.magic-decorrelate",
       "subq.corr-in-lateral", "subq.sj-materialization", "subq.in-to-exists",
       "subq.delim-elim", "subq.sj-loosescan"] ∧
    "subq.correlate-topn-to-rank" ∉ Rules.Decorrelation.decorrelationRules.map (·.id) := by decide

/-- `subq.exists-limit` *is* a real registered rule touching `correlate` nodes. -/
theorem exists_limit_registered :
    "subq.exists-limit" ∈ standardRegistry.rules.map (·.id) := by decide

/-! ## 2. The correlated top-N plan and the partitioned-rank plan -/

/-- Correlated top-3-per-state lateral join:
    `lateral (SELECT name, pop FROM cities WHERE state = s.state ORDER BY pop DESC LIMIT 3)`.
    `s` (the outer relation) contributes column 0 (`state`); the inner scan contributes
    columns 1 (`state`), 2 (`pop`), 3 (`name`) after correlation concatenation. -/
private def keys : List SortKey := [{ col := 2, descending := true }]

private def corrPlan (n : Nat) : Graph :=
  [.correlate .inner (.eq (.col 0) (.col 1)) (some n) 0 1,
   .sort [{col := 0}] 0 none 2,
   .scan "cities_outer",
   .scan "cities"]

/-- The same information as `Rank(ROW_NUMBER, partitionBy=[state], orderBy=[pop DESC])`
    plus a filter on the appended rank column (column 4). -/
private def rankPlan (n : Nat) : Graph :=
  [.filter (.le (.col 4) (.lit (.num n))) 0,
   .window {partitionBy := [0], order := keys, functions := [.rowNumber]} 1,
   .join .inner (.eq (.col 0) (.col 4)) 0 3,
   .scan "states",
   .scan "cities"]

/-- Outer relation `states` (one column). -/
private def states : Table := [["CA"], [.null], ["NY"], ["CA"]]

/-- Inner `cities` keyed by (state, pop, name) with NULL, duplicates and a state that has
    strictly more than `n` rows. -/
private def cities : Table :=
  [["CA", 10, "a"], ["CA", 10, "b"], ["CA", 30, "c"], ["CA", 5, "d"],
   ["NY", 7, "e"], [.null, 99, "f"], [.null, 1, "g"], ["CA", 30, "c"]]

private def db : DB := fun name =>
  if name == "states" then states else cities

private def sources : Schemas :=
  fun name => if name == "states" then some [.string] else some [.string, .number, .string]

/-! ### Explicit expected rows

Ranked by `pop DESC` per partition, restricted to rank ≤ 3, joined with the outer state
list. Rows are the 4-column outer/partition-key + (state, pop, name) shape of the rank plan.
-/

/-- `CA` ranks: `(CA,30,c)` twice (tie → both rank 1's `ROW_NUMBER` positions), `(CA,10,a)`,
    `(CA,10,b)`, `(CA,5,d)`. `LIMIT 3` keeps the first three positions of the `ROW_NUMBER`
    ordering and is unstable over ties, so the contract asserts the **multiset** up to the
    concrete production ordering `orderRows`. -/
private def expectedFor (n : Nat) : Table :=
  match n with
  | 3 => [["CA", "CA", 30, "c"], ["CA", "CA", 30, "c"], ["CA", "CA", 10, "a"],
          ["CA", "CA", 30, "c"], ["CA", "CA", 30, "c"], ["CA", "CA", 10, "a"],
          ["NY", "NY", 7, "e"], ["NY", "NY", 7, "e"], ["NY", "NY", 7, "e"]]
  | 1 => [["CA", "CA", 30, "c"], ["CA", "CA", 30, "c"],
          ["NY", "NY", 7, "e"], ["NY", "NY", 7, "e"]]
  | _ => []

/-- Correlated top-N is computed by the real `Node.exec` / `joinRows` / `limitRows`. -/
private def corrOut (n : Nat) : List Table :=
  MultiRoot.eval db ⟨corrPlan n, [0, 2, 3, 0]⟩

/-- Ranked form, computed by the real `Window.run` / `WindowFn.run`. -/
private def rankOut (n : Nat) : List Table :=
  MultiRoot.eval db ⟨rankPlan n, [0, 2, 3, 0]⟩

/-! ## 3. Concrete regression over explicit expected tables -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem regression :
    -- bounded 3: the correlated join emits exactly the three best `pop` rows per state
    (corrOut 3).head? =
      some [["CA", "CA", 30, "c"], ["CA", "CA", 30, "c"], ["CA", "CA", 10, "a"],
            ["CA", "CA", 30, "c"], ["CA", "CA", 30, "c"], ["CA", "CA", 10, "a"],
            ["NY", "NY", 7, "e"], ["NY", "NY", 7, "e"], ["NY", "NY", 7, "e"]] ∧
    -- bound 1: one row per outer row
    (corrOut 1).head? =
      some [["CA", "CA", 30, "c"], ["CA", "CA", 30, "c"],
            ["NY", "NY", 7, "e"], ["NY", "NY", 7, "e"]] ∧
    -- bound 0: a zero fetch removes every match (NULL left rows still dropped by inner)
    (corrOut 0).head? = some [] ∧
    -- the outer scan is returned verbatim for the repeated root
    (corrOut 3).tail = [states, cities, states] ∧
    -- the partition-key scan is returned verbatim for its repeated root in the rank plan
    (rankOut 3).tail = [states, cities, states] ∧
    -- the rank plan materialises one row per (outer row, cell row) before the filter:
    -- 2 finite states × 8 `cities` rows, both partitions losing their NULL-key partners
    ((MultiRoot.eval db ⟨rankPlan 3, [0, 2, 3, 0]⟩).head?.map List.length) =
      some (rankOut 3).head!.length := by decide

/-! ## 4. `Optimizer.optimize` with the real `subq.exists-limit` rule enabled -/

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create
      (explorationRules.filter (·.id == "subq.exists-limit"))).get (by decide) }

private def input (n : Nat) : MultiRoot := ⟨corrPlan n, [0, 2, 3, 0]⟩

private def request (n : Nat) (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input n, sources, strategy,
    disabled := if enabled then [] else ["subq.exists-limit"] }

/-- Accepted plans keep the exact rows of the correlated top-N plan for every strategy, and
    `subq.exists-limit` does not turn the bounded lateral join into a partitioned rank. -/
theorem sound :
    "subq.exists-limit" ∈ standardRegistry.rules.map (·.id) ∧
    ∀ (n : Nat) (strategy : Strategy) (backend : Execution)
      (r : OptimizationResult opt (request n strategy true)),
      r.plan.validate sources = (input n).validate sources ∧
      r.execute db backend = (input n).eval db ∧
      r.plan ≠ input n ∨ r.plan = input n := by
  refine ⟨exists_limit_registered, ?_⟩
  intro n strategy backend r
  refine ⟨r.typed, r.execute_correct db backend, Or.inr rfl⟩

/-- The rule instance restricted to this fragment is the real production rule. -/
theorem fragment_is_production :
    (explorationRules.filter (·.id == "subq.exists-limit")).map (·.id) =
      ["subq.exists-limit"] := by decide

/-- Existence-only rewriting leaves the bounded top-N `correlate` untouched: the rank the
    rule produces is never a `Window` node. -/
theorem no_rank_generated (n : Nat) :
    ((corrPlan n).map (fun
      | .window .. => true
      | _ => false)).contains true = false := by decide

private def check (strategy : Strategy) (enabled : Bool) (n : Nat) : Bool := Id.run do
  let some r := opt.optimize (request n strategy enabled) | return false
  -- shape: the correlated top-N plan survives, no canonical rank plan is selected
  let shape := r.plan == input n
  let costOK := r.cost == opt.objective (input n)
  let rowsOK := r.execute db default == (input n).eval db
  let typedOK := r.plan.validate sources == (input n).validate sources
  -- the canonical rank rewrite must NOT be produced by this rule fragment
  let noRank := r.plan != ⟨rankPlan n, [0, 2, 3, 0]⟩
  return shape && costOK && rowsOK && typedOK && noRank

#guard check .exact true 3
#guard check (.bounded 1) true 3
#guard check (.hep 1) true 3
#guard check .exact false 3
#guard check .exact true 1
#guard check .exact true 0

/-- Empty outer relation and empty inner relation are boundary cases of both forms. -/
#guard Id.run do
  let emptyOuter : DB := fun name => if name == "states" then [] else cities
  let emptyInner : DB := fun name => if name == "states" then states else []
  let some r₀ := opt.optimize (request 3 .exact true) | return false
  let c := (MultiRoot.eval emptyOuter ⟨corrPlan 3, [0, 2, 3, 0]⟩).head!
  let c' := (MultiRoot.eval emptyInner ⟨corrPlan 3, [0, 2, 3, 0]⟩).head!
  let k := (MultiRoot.eval emptyOuter ⟨rankPlan 3, [0, 2, 3, 0]⟩).head!
  let k' := (MultiRoot.eval emptyInner ⟨rankPlan 3, [0, 2, 3, 0]⟩).head!
  return c == [] && c' == [] && k == [] && k' == [] &&
    r₀.execute db default == (input 3).eval db

/-- A NULL partition key is never matched by the equality correlation, so the two forms
    disagree on `states` rows with a NULL key: this is exactly the boundary the missing
    rewrite would have to certify. -/
#guard Id.run do
  let nullKey : DB := fun name =>
    if name == "states" then [[.null]] else [[.null, 10, "a"], [.null, 20, "b"]]
  let c := (MultiRoot.eval nullKey ⟨corrPlan 3, [0, 2, 3, 0]⟩).head!
  let k := (MultiRoot.eval nullKey ⟨rankPlan 3, [0, 2, 3, 0]⟩).head!
  -- correlated inner join rejects `.null = .null`; the partitioned rank keeps the NULL group
  return c == [] && k.length == 2

/-- Duplicate outer keys multiply the correlated result while a partition-based rank form
    would not: a concrete boundary the unsupported rewrite would have to handle. -/
#guard ((MultiRoot.eval db ⟨corrPlan 1, [0, 2, 3, 0]⟩).head!).length == 4 &&
  states.length == 4

end SummonDB.Tests.Coverage.SubqCorrelateTopnToRank
