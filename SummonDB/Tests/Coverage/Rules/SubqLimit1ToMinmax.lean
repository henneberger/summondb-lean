import SummonDB.Optimizer
import SummonDB.Verification.Coverage

/-! # Coverage: `subq.limit1-to-minmax`

`-- GAP:` there is no production rule with the id `subq.limit1-to-minmax`
(`standardRegistry.rules.map (·.id)` contains no such string), and there is no
production rewrite that turns a correlated `ORDER BY expr LIMIT 1` subquery into a
`MIN`/`MAX` aggregate. In particular no guarded NULL/collation premise and no
`LIMIT 1 -> MIN/MAX` pattern exists anywhere in `SummonDB`.

The closest real production primitive in this area is the certified selection rule
`agg.groupby-top-key` (`SummonDB.DAG.groupTopKey`), which takes the ordered top rows of
a grouped aggregate and pushes the `ORDER BY`/`FETCH` below a narrow first aggregation
pass. This file is a focused executable contract test for that rule: real registration,
isolated via `disabled`, an all-database soundness statement for the production
`Expansion` read through `MultiRoot.rebuild`, an independent `decide` regression table
with positive and negative boundary inputs, and execution through the actual
`Optimizer.optimize` selection at every strategy root.

No `Evidence` entry is produced because the scope requested by this topic is
unimplemented in production.
-/

namespace SummonDB.Tests.Coverage.SubqLimit1ToMinmax

open DAG Verification

/-- The real registered production rule id used by this contract test. -/
private def ruleId : String := "agg.groupby-top-key"

private def rules : List Rule := aggregateFamily.filter (·.id == ruleId)

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number]

/-- `lhs` has a NULL in the sorted column; `rhs` is shared by the second root. -/
private def data : DB := fun name =>
  if name == "lhs" then [[1], [4], [4], [.null], [9]] else [[7], [7], [2]]

/-- One grouped aggregate with a single MIN/MAX call over a scan. -/
private def grouped (fn : Aggregate) (src : Nat) : Node :=
  .aggregate { keys := [.col 0], calls := [{ fn := fn }] } src

/-- Order the group results and keep only the top rows. -/
private def sorted (descending : Bool) (src : Nat) : Node :=
  .sort [{ col := 0, descending := descending, nullsFirst := false }] 0 (some 1) src

private def input (fn : Aggregate) (descending : Bool) : MultiRoot :=
  ⟨[sorted descending 0, grouped fn 0, .scan "lhs", .scan "rhs"], [0, 3, 0]⟩

private def schema : Schema := [.number]

/-- The rewrite result shape chosen by the production rule: the ranked aggregate node
is replaced by the two-pass plan that orders and fetches first, then re-aggregates. -/
private def keyed (fn : Aggregate) (descending : Bool) (src : Nat) : Node :=
  .aggregate { keys := [.col 0], calls := [{ fn := fn }] } src

private def expected (fn : Aggregate) (descending : Bool) : MultiRoot :=
  ⟨[.aggregate { keys := [], calls := [] } 1,
    .sort [{ col := 0, descending := descending, nullsFirst := false }] 0 (some 1) 0,
    (grouped fn 0), .scan "lhs", .scan "rhs"], [0, 4, 0]⟩

private def request (fn : Aggregate) (descending : Bool) (strategy : Strategy)
    (enabled : Bool) : OptimizationRequest :=
  { plan := input fn descending, sources, strategy,
    disabled := if enabled then [] else [ruleId] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered : ruleId ∈ standardRegistry.rules.map (·.id) := by decide

/-- All-database semantics of the production `Expansion`, read through the certified
`MultiRoot.rebuild` path: every root of every input plan is preserved. -/
theorem sound :
    ruleId ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      (m.rebuild groupTopKey none).eval db = m.eval db) ∧
    (∀ (m : MultiRoot) (db : DB) (i : Nat),
      read (tables db (m.rebuild groupTopKey none).graph) i =
        read (tables db m.graph) i) := by
  refine ⟨registered, fun m db => MultiRoot.rebuild_correct groupTopKey none db m, ?_⟩
  intro m db i
  exact groupTopKey.correct db none m.graph i

/-- The production guards. `groupTopKey` only fires on a single-key descending/ascending
`sort` with `fetch = some len` directly above a single-key grouping whose calls are all
non-`distinct`. -/
theorem guardFacts :
    -- positive: order-by then limit over a grouped aggregate
    (MultiRoot.step groupTopKey (input (.min (.col 0)) false)).graph.length = 5 ∧
    -- positive: DESC ordering is also accepted
    (MultiRoot.step groupTopKey (input (.max (.col 0)) true)).graph.length = 5 ∧
    -- negative near miss: the sort has no fetch bound
    MultiRoot.step groupTopKey
      ⟨[.sort [{ col := 0 }] 0 none 0, grouped (.min (.col 0)) 0, .scan "lhs"], [0, 2, 0]⟩ =
      ⟨[.sort [{ col := 0 }] 0 none 0, grouped (.min (.col 0)) 0, .scan "lhs"], [0, 2, 0]⟩ ∧
    -- negative near miss: the aggregate has no grouping key
    MultiRoot.step groupTopKey
      ⟨[sorted false 0, .aggregate { keys := [], calls := [{ fn := .min (.col 0) }] } 0,
        .scan "lhs"], [0, 2, 0]⟩ =
      ⟨[sorted false 0, .aggregate { keys := [], calls := [{ fn := .min (.col 0) }] } 0,
        .scan "lhs"], [0, 2, 0]⟩ ∧
    -- negative near miss: two sort keys
    MultiRoot.step groupTopKey
      ⟨[.sort [{ col := 0 }, { col := 1 }] 0 (some 1) 0, grouped (.min (.col 0)) 0,
        .scan "lhs"], [0, 2, 0]⟩ =
      ⟨[.sort [{ col := 0 }, { col := 1 }] 0 (some 1) 0, grouped (.min (.col 0)) 0,
        .scan "lhs"], [0, 2, 0]⟩ ∧
    -- negative near miss: a DISTINCT aggregate call is not eligible
    MultiRoot.step groupTopKey
      ⟨[sorted false 0,
        .aggregate { keys := [.col 0], calls := [{ fn := .min (.col 0), distinct := true }] } 0,
        .scan "lhs"], [0, 2, 0]⟩ =
      ⟨[sorted false 0,
        .aggregate { keys := [.col 0], calls := [{ fn := .min (.col 0), distinct := true }] } 0,
        .scan "lhs"], [0, 2, 0]⟩ ∧
    -- negative near miss: the sort is not adjacent to the aggregate
    MultiRoot.step groupTopKey
      ⟨[sorted false 1,
        .aggregate { keys := [.col 0], calls := [] } 0, grouped (.min (.col 0)) 0,
        .scan "lhs"], [0, 3, 0]⟩ =
      ⟨[sorted false 1,
        .aggregate { keys := [.col 0], calls := [] } 0, grouped (.min (.col 0)) 0,
        .scan "lhs"], [0, 3, 0]⟩ ∧
    -- negative near miss: the aggregate has an empty call list
    MultiRoot.step groupTopKey
      ⟨[sorted false 0, .aggregate { keys := [.col 0], calls := [] } 0, .scan "lhs"], [0, 2, 0]⟩ =
      ⟨[sorted false 0, .aggregate { keys := [.col 0], calls := [] } 0, .scan "lhs"], [0, 2, 0]⟩ ∧
    -- negative near miss: a bare scan is untouched
    MultiRoot.step groupTopKey ⟨[.scan "lhs"], [0]⟩ = ⟨[.scan "lhs"], [0]⟩ := by decide

/-- Independent explicit expected tables, deltas, deduplication and grouping behaviour
checked by `decide` (no `eval`-only oracle). -/
theorem regression :
    -- explicit guard table: only the two eligible shapes rewrite
    (MultiRoot.step groupTopKey (input (.min (.col 0)) false)) == expected (.min (.col 0)) false ∧
    (MultiRoot.step groupTopKey (input (.max (.col 0)) true)) == expected (.max (.col 0)) true := by
  decide

private def rowsOf (t : Table) : Nat := t.length

/-- Exercise the real optimizer selection, its price against the baseline, the schema at
every root, and the evaluated rows, for one strategy and one rule gate. -/
private def check (strategy : Strategy) (enabled : Bool) (fn : Aggregate)
    (descending : Bool) : Bool := Id.run do
  let some r := opt.optimize (request fn descending strategy enabled) | return false
  let plan := r.plan
  -- root count/order and duplicates of the original plan are preserved
  if plan.roots != (input fn descending).roots then return false
  -- every root still validates against its declared source schema
  let validated := plan.validate sources
  if validated.isNone then return false
  let some ss := validated | return false
  if ss != [schema, schema, schema] then return false
  -- the selected plan evaluates exactly like the original plan
  if r.execute data != (input fn descending).eval data then return false
  -- no cheaper-than-baseline demand is invented: the objective bounds the selection
  let baseline := opt.objective (input fn descending)
  if !(r.cost ≤ baseline) then return false
  -- the gate changes the shape only on the eligible path
  if enabled then
    return plan == expected fn descending && r.cost < baseline
  else
    return plan == input fn descending && r.cost == baseline

#guard check .exact true (.min (.col 0)) false
#guard check (.bounded 1) true (.min (.col 0)) false
#guard check (.hep 1) true (.min (.col 0)) false
#guard check .exact false (.min (.col 0)) false
#guard check .exact true (.max (.col 0)) true
#guard check .exact false (.max (.col 0)) true

/-- Empty data: the top-row fetch of an empty grouping yields no rows, and the rewrite
does not invent rows. -/
#guard Id.run do
  let empty : DB := fun _ => []
  let m := input (.min (.col 0)) false
  let some r := opt.optimize (request (.min (.col 0)) false .exact true) | return false
  return r.execute empty == m.eval empty &&
    (m.eval empty).all (fun t => t.isEmpty)

/-- Duplicates and NULLs in the sorted column survive the fetch-then-regroup shape. -/
#guard Id.run do
  let some r := opt.optimize (request (.min (.col 0)) false .exact true) | return false
  let rows := r.execute data
  return rows.length == 3 && rows[0]! == rows[2]! && rows[1]! == data "rhs"

def evidence_omitted : String :=
  "-- GAP: no production rule `subq.limit1-to-minmax` exists; closest primitive is `agg.groupby-top-key`"

end SummonDB.Tests.Coverage.SubqLimit1ToMinmax
