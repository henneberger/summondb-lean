import SummonDB.Optimizer
import SummonDB.Verification.Coverage

/-!
# `agg.distinct-shared-state` — shared distinct state across distinct aggregates

-- GAP: production registers no rule under the ID `agg.distinct-shared-state`.
-- The aggregate family (`SummonDB.Rules.Aggregate.Registry`) exposes
-- `agg.distinct-split`, `agg.distinct-to-groupby`, `agg.distinct-join-components`,
-- `aggregate.call-simplify`, `aggregate.reuse`; there is no shared-distinct-state
-- rewrite. `evidence` is therefore omitted for this topic.

The contract is pinned on the real production primitive that *is* the shared
distinct state: `AggCall.run` builds one `distinctBy` state per call whose
comparison key is the aggregate argument (`Aggregate.argument`), and
`AggCall.run_distinct_set_congr` states that this state depends only on the
SET of input rows. Two DISTINCT aggregates over one argument therefore share
one state and differ only in the aggregate function applied on top of it.
-/

namespace SummonDB.Tests.Coverage.AggDistinctSharedState
open DAG Verification

/-! ## 1. One distinct state per aggregate argument -/

/-- The deduplication predicate `AggCall.run` uses for a DISTINCT call: the
    aggregate argument when the aggregate has one, otherwise the whole row. -/
def distinctEq (fn : Aggregate) (a b : Row) : Bool :=
  match fn.argument with
  | none => a == b
  | some e => e.eval a == e.eval b

/-- The three DISTINCT calls of the motivating query share one argument, so they
    select the same distinct state. -/
private def calls : List AggCall :=
  [ { fn := .countExpr (.col 1), distinct := true, filter := .const true }
  , { fn := .countExpr (.col 1), distinct := true, filter := .eq (.col 2) (.lit (.num 1)) }
  , { fn := .sum (.col 1), distinct := true, filter := .const true } ]

theorem shared_argument :
    calls.all (fun c => c.distinct) = true ∧
    calls.all (fun c => c.fn.argument = some (.col 1)) = true := by
  decide

/-- `Aggregate.argument` is what the shared distinct state is keyed on:
    `COUNT(expr)`/`SUM`/`MIN`/`MAX` key on their argument, while `COUNT(*)` has
    no argument and therefore cannot share such a state. -/
theorem distinct_state_key :
    distinctEq (.countExpr (.col 1)) [7, 2] [9, 2] = true ∧
    distinctEq (.countExpr (.col 1)) [7, 2] [9, 3] = false ∧
    distinctEq .count [7, 2] [9, 2] = false ∧
    Aggregate.argument .count = none := by
  decide

/-- Distinct state depends only on the SET of input rows: duplicating rows does
    not change a DISTINCT aggregate's result. -/
theorem distinct_ignores_duplicates :
    AggCall.run { fn := .countExpr (.col 1), distinct := true }
        [[1, 2, 1], [1, 2, 0], [1, 2, 1], [1, 3, 1]] =
      AggCall.run { fn := .countExpr (.col 1), distinct := true }
        [[1, 2, 1], [1, 2, 0], [1, 3, 1]] := by
  decide

/-- The production theorem behind that: a DISTINCT call depends only on the set
    of input rows, hence all DISTINCT aggregates over one argument read one
    shared distinct state. -/
theorem shared_state_sound :
    ∀ (call : AggCall), call.distinct = true →
      ∀ {t₁ t₂ : Table}, SetEq t₁ t₂ → call.run t₁ = call.run t₂ :=
  fun call hd _ _ h => AggCall.run_distinct_set_congr call hd h

/-! ## 2. Every distinct aggregate over that argument agrees on the state -/

set_option maxHeartbeats 1000000 in
/-- Inside one grouping the calls over the shared argument apply different
    aggregate functions to the same deduplicated state: `COUNT(DISTINCT u)` is 2
    (values 2 and 3, NULL dropped), the filtered count is 1, and
    `SUM(DISTINCT u)` is 2 + 3 = 5. -/
theorem one_shared_state :
    Grouping.run { keys := [.col 0], calls := calls }
      [[1, 2, 1], [1, 2, 0], [1, 3, 1], [1, .null, 1], [1, .null, 0]] =
      [[1, 2, 1, 5]] := by
  decide

/-- Calls with different arguments do not share state: over the same rows,
    `COUNT(DISTINCT u)` and `COUNT(DISTINCT v)` count independently. -/
theorem different_arguments_do_not_share :
    Grouping.run { keys := [], calls :=
        [ { fn := .countExpr (.col 1), distinct := true }
        , { fn := .countExpr (.col 2), distinct := true } ] }
      [[1, 2, 1], [1, 2, 2], [1, 3, 2], [1, .null, 2]] = [[4, 2]] := by
  decide

/-! ## 3. Boundary inputs -/

/-- Empty input: the shared distinct state is empty and `SUM` over it is NULL. -/
theorem boundary_empty :
    Grouping.run { keys := [], calls := calls } [] = [[0, 0, .null]] := by
  decide

/-- A single row: one distinct value, counted and summed once. -/
theorem boundary_single_row :
    Grouping.run { keys := [], calls := calls } [[0, 1, 1]] = [[1, 1, 1]] := by
  decide

/-- All-NULL argument: NULL is one distinct value, so the filtered count is 0
    and `SUM(DISTINCT u)` is NULL. -/
theorem boundary_all_null :
    Grouping.run { keys := [], calls := calls } [[1, .null, 1], [1, .null, 0]] =
      [[2, 0, .null]] := by
  decide

/-! ## 4. The nearest registered rule over DISTINCT aggregate lists -/

private def rules := aggregateFamily.filter (·.id == "agg.distinct-split")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100 }, registry := (Registry.create rules).get (by decide) }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered :
    "agg.distinct-split" ∈ standardRegistry.rules.map (·.id) ∧
    rules.map (·.id) = ["agg.distinct-split"] := by decide

private def input : MultiRoot :=
  ⟨[.aggregate { keys := [], calls := [ { fn := .countExpr (.col 0), distinct := true }
                                      , { fn := .count } ] } 0,
    .scan "items"], [0, 1]⟩

private def expectedPlan : MultiRoot :=
  ⟨[.join .inner (.const true) 0 1,
    .aggregate { keys := [], calls := [{ fn := .count }] } 1,
    .scan "items"], [0, 1]⟩

set_option maxHeartbeats 1000000 in
/-- The registered rule extracts the DISTINCT call into its own grouping over the
    same input — one distinct-state operator — and reads it back through a cross
    join instead of alternating state per call. -/
theorem distinct_split_extracts_state :
    MultiRoot.step distinctSplit input = expectedPlan := by decide

private def data : DB := fun name => if name == "items" then [[2], [2], [2], [3], [.null]] else []

private def sources : Schemas := fun name => if name == "items" then some [.number] else some []

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["agg.distinct-split"] }

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == expectedPlan else r.plan == input
  let costOK := if enabled then r.cost < opt.objective input else r.cost == opt.objective input
  return shape && costOK && r.execute data == input.eval data &&
    r.plan.validate sources == input.validate sources

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

set_option maxHeartbeats 2000000 in
theorem registered_plan_valid :
    (MultiRoot.step distinctSplit input).validate sources = input.validate sources := by
  decide

end SummonDB.Tests.Coverage.AggDistinctSharedState
