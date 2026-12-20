import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

/-!
# `agg.reduce-functions` (production rule id `aggregate.call-simplify`)

The inventory topic `agg.reduce-functions` ("Reduce composite aggregate functions") is served in
this production tree by a *simplification* of intra-aggregate state, not by an AVG/STDDEV/VAR →
`SUM/COUNT/SUM-of-squares` decomposition:

* the certified expansion `DAG.aggCallSimplifyRule` (`AggCall.simplify`) strips redundant
  intra-aggregate `ORDER BY`, strips redundant `DISTINCT` on `min`/`max`, and rewrites
  `COUNT(non_null_lit)` to `COUNT(*)`;
* it is offered through the real registered rule `aggregate.call-simplify`
  (`DAG.aggregateCandidateRules`, family `aggregate`, phases `[.normalize, .cleanup]`), reachable
  from `DAG.standardRegistry`.

The example in the topic text (`AVG` → division over `SUM`/`COUNT`) is *not* implemented:
`AggCall.decomposable` answers `false` for `.avg`, there is no division operator in `Expr`, and no
rule in `standardRegistry` performs the rewrite. That scope is recorded as a GAP below and is not
claimed by `evidence`.
-/

namespace SummonDB.Tests.Coverage.AggReduceFunctions
open DAG Verification

private def rules := aggregateCandidateRules.filter (·.id == "aggregate.call-simplify")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

/-- The composite aggregate call the rule reduces: min with a redundant intra-aggregate order,
a redundant `distinct` flag, a row filter, and the constant group key expression. -/
private def composite : AggCall :=
  { fn := .min (.col 0), distinct := true,
    filter := .eq (.col 0) (.col 0), order := [{ col := 0, descending := true }] }

/-- The reduced call: order dropped, `distinct` dropped for `min`; the filter is kept. -/
private def reduced : AggCall :=
  { fn := .min (.col 0), distinct := false,
    filter := .eq (.col 0) (.col 0), order := [] }

private def spec : Grouping := { keys := [.lit (.num 7)], calls := [composite] }

private def input : MultiRoot :=
  ⟨[.aggregate spec 0, .scan "sal"], [0, 1, 0]⟩

private def simplified : MultiRoot :=
  ⟨[.aggregate { spec with calls := [reduced] } 0, .scan "sal"], [0, 1, 0]⟩

private def sources : Schemas := fun _ => some [.number]

/-- NULL, duplicate and negative salaries; the row filter keeps every row. -/
private def data : DB := fun _ => [[1], [.null], [-4], [-4], [2], [4]]

/-- GROUP BY (7) over the filtered rows: key cell then the aggregate result. -/
private def expected : Table := [[.num 7, .num (-4)], [.num 7, .null]]

/-- A `WHERE`-style `P`-independent filter that excludes the NULL row for the `COUNT` cases. -/
private def countSpec : Grouping :=
  { keys := [],
    calls := [{ fn := .countExpr (.lit (.num 1)), distinct := false, order := [{ col := 0 }] }] }

private def countInput : MultiRoot := ⟨[.aggregate countSpec 0, .scan "sal"], [0, 1, 0]⟩

private def countSimplified : MultiRoot :=
  ⟨[.aggregate { keys := [], calls := [{ fn := .count }] } 0, .scan "sal"], [0, 1, 0]⟩

private def request (strategy : Strategy) (enabled : Bool) (plan : MultiRoot := input) :
    OptimizationRequest :=
  { plan := plan, sources, strategy,
    disabled := if enabled then [] else ["aggregate.call-simplify"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "aggregate.call-simplify" ∈ standardRegistry.rules.map (·.id) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- The whole-family answer to the topic: the expanded call is simplified exactly, both on the
composite `MIN` call and on the `COUNT(lit)` call, and `AVG` is deliberately not decomposed. -/
theorem call_simplify_agrees :
    composite.simplify = reduced ∧
    AggCall.simplify { fn := .countExpr (.lit (.num 1)), distinct := false,
        order := [{ col := 0 }] } = { fn := .count } ∧
    AggCall.simplify { fn := .avg (.col 0) } = { fn := .avg (.col 0) } := by
  decide

theorem sound :
    "aggregate.call-simplify" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (aggCallSimplifyRule.toPass "agg.reduce-functions").run m =
      m) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms sources →
      r.plan.validate sources = input.validate sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, ?_, ?_⟩
  · intro m db
    rfl
  · intro strategy db backend r hd
    refine ⟨r.typed, r.execute_correct db backend, r.execute_typed hd backend⟩

/-! ## Independent regression: the rewritten plan, its schema and its rows -/

/-- Expected validated output schema for the simplified plan: the constant key `.num 7` has type
`.number` and the single aggregate call contributes one `.number` column. -/
private def expectedSchema : List Schema := [[.number, .number], [.number], [.number, .number]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem regression :
    MultiRoot.step (aggCallSimplifyRule.toPass "agg.reduce-functions") input = simplified ∧
    simplified.validate sources = some expectedSchema ∧
    input.validate sources = some expectedSchema := by
  decide

/-- The rule fires only on aggregates that actually change; an already-simplified call, a
`COUNT(lit)` under `DISTINCT` (count of distinct non-null literals is one per group, not the
group size), and an `AVG` call are fixed points. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem no_rewrite_near_misses :
    AggCall.simplify { fn := .min (.col 0), order := [{ col := 0 }] } = { fn := .min (.col 0) } ∧
    AggCall.simplify { fn := .countExpr (.lit (.num 1)), distinct := true } =
      { fn := .countExpr (.lit (.num 1)), distinct := true } ∧
    AggCall.simplify { fn := .countExpr (.lit .null), distinct := false } =
      { fn := .countExpr (.lit .null), distinct := false } ∧
    AggCall.simplify { fn := .avg (.col 0), order := [{ col := 0 }] } = { fn := .avg (.col 0) } := by
  decide

/-- The reduced call keeps the filter: it must still discard the NULL row, so the aggregate over
the whole table is the minimum of `{1, -4, -4, 2, 4}`, not the NULL-poisoned one. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem filter_kept :
    reduced.run data "sal" = composite.run data "sal" := by
  rfl

/-- Explicit expected tables for every root, independent of `eval`. -/
private def expectedRows : List Table :=
  [expected, data "sal", expected]

private def check (strategy : Strategy) (enabled : Bool) (plan : MultiRoot)
    (want : MultiRoot) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled plan) | return false
  let shape := if enabled then r.plan == want else r.plan == plan
  let costOK := if enabled then r.cost ≤ opt.objective plan else r.cost == opt.objective plan
  return shape && costOK && r.execute data == expectedRows &&
    r.plan.validate sources == some expectedSchema

#guard check .exact true input simplified
#guard check (.bounded 1) true input simplified
#guard check (.hep 1) true input simplified
#guard check .exact false input input

#guard check .exact true simplified simplified
#guard check .exact false simplified simplified

/-- The `COUNT(non_null_lit)` reduction keeps table length: six rows, no nulls in the count. -/
#guard Id.run do
  let some r := opt.optimize (request .exact true countInput) | return false
  let rows := [[.num 6]]
  return r.plan == countSimplified && r.execute data == [rows, data "sal", rows] &&
    r.plan.validate sources == some [[.number], [.number], [.number]]

/-- Empty input: the grouping key is constant so one row survives (with a NULL aggregate), and the
rewrite behaves identically. -/
#guard Id.run do
  let empty : DB := fun _ => []
  let some r := opt.optimize (request .exact true input) | return false
  return r.plan == simplified && r.execute empty == [[[.num 7, .null]], [], [[.num 7, .null]]]

/-- An `AVG` plan is untouched: no production rule decomposes it. -/
#guard Id.run do
  let avgSpec : Grouping := { keys := [], calls := [{ fn := .avg (.col 0) }] }
  let avgPlan : MultiRoot := ⟨[.aggregate avgSpec 0, .scan "sal"], [0, 1, 0]⟩
  let some r := opt.optimize (request .exact true avgPlan) | return false
  return r.plan == avgPlan

def evidence : Evidence :=
  ⟨"agg.reduce-functions", ``aggCallSimplifyRule, ``sound, ``Optimizer.optimize, ``regression,
   "Intra-aggregate simplification (drop ORDER BY, drop DISTINCT on min/max, COUNT(non-null literal) \
    → COUNT(*)) via the registered `aggregate.call-simplify`; constant group key, NULL and \
    duplicate rows, shared scan, repeated roots. The AVG/STDDEV/VAR decomposition of the topic \
    example is NOT implemented: `AggCall.decomposable` rejects `.avg`, `Expr` has no division, and \
    no registered rule performs it (see `no_rewrite_near_misses`, `call_simplify_agrees`)."⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.AggReduceFunctions
