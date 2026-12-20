import SummonDB.Optimizer
import SummonDB.Verification.Coverage

/-!
# `agg.two-phase` — local/global (partial/final) aggregation

Production rule `agg.two-phase` (`SummonDB.DAG.partialGatherRule`, registered in
`SummonDB.DAG.aggregateCandidateRules` and `standardRegistry`) rewrites

    aggregate spec (exchange .single (union all l r))

into a *two-phase* plan: one local partial aggregate per `UNION ALL` branch, a single
exchange of the *partial states*, and one final rollup aggregate over the merged states:

    aggregate spec.finalRollup (exchange .single (union all (aggregate spec l) (aggregate spec r)))

The certified semantic core is `Grouping.run_unionAll_pushdown`, which states that for a
`spec` whose `pushableThroughUnionAll` holds, rolling the partial per-branch states up
equals aggregating the whole branch concatenation. Validity therefore depends on the
aggregate being *decomposable* (`AggCall.decomposable`): `COUNT`/`COUNT(expr)`/`SUM` without
`DISTINCT` and `MIN`/`MAX` split into a combine operation over a state type, while `AVG`
and `DISTINCT` aggregates are rejected.

The plan under test uses the multi-root plan `⟨g, [0, 2, 3]⟩`: root 0 is the grouped
aggregate over the single-exchange `UNION ALL`, root 2 is the shared `UNION ALL`, and
root 3 keeps an ungathered scan consumer.
-/

namespace SummonDB.Tests.Coverage.AggTwoPhase
open DAG Verification

private def ruleId : String := "agg.two-phase"

/-- Rule selection by registered topic ID from `standardRegistry`. -/
private def sourceRules : List Rule :=
  standardRegistry.rules.filter (·.id == ruleId)

/- Isolated optimizer: only `agg.two-phase` may fire, all other rules are absent. -/
set_option maxRecDepth 8192 in
private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create sourceRules).get (by decide) }

/-- Grouped aggregate over a single key column. -/
private def groupSpec (c : AggCall) : Grouping :=
  { keys := [.col 0], calls := [c] }

/-- Single-phase input: one grouped aggregate reading a single-exchange `UNION ALL`. -/
private def input (c : AggCall) : MultiRoot :=
  ⟨[.aggregate (groupSpec c) 0, .exchange .single 0, .union true 0 1,
     .scan "left", .scan "right"], [0, 2, 3]⟩

/-- Expected plan after applying `partialGatherRule.toPass ruleId`. -/
private def expected (c : AggCall) : MultiRoot :=
  (input c).step (partialGatherRule.toPass ruleId)

/-- Two numeric columns per source table: `.col 0` is the grouping key, `.col 1` the measure. -/
private def sources : Schemas := fun _ => some [.number, .number]

/-- Concrete data with NULLs, duplicate grouping keys, and an unmatched key across branches. -/
private def data : DB := fun name =>
  if name == "left" then [[1, .null], [2, .null], [2, .null]]
  else [[1, .null], [.null, .null], [4, .null]]

/-- An all-NULL measure column. -/
private def dataNullMeasures : DB := fun name =>
  if name == "left" then [[1, .null], [2, .null]]
  else [[2, .null], [.null, .null]]

/-- Empty inputs: no groups at all from either branch. -/
private def dataEmpty : DB := fun _ => []

private def request (c : AggCall) (strategy : Strategy) (enabled : Bool) :
    OptimizationRequest :=
  { plan := input c, sources, strategy,
    disabled := if enabled then [] else [ruleId] }

private def sample : AggCall :=
  { fn := .sum (.col 1), distinct := false, filter := .const true, order := [] }

/-- Measures that split into a combine operation over a state type. -/
private def decomposableCalls : List AggCall :=
  [ { fn := .count, distinct := false, filter := .const true, order := [] },
    { fn := .countExpr (.col 1), distinct := false, filter := .const true, order := [] },
    { fn := .sum (.col 1), distinct := false, filter := .const true, order := [] },
    { fn := .min (.col 1), distinct := false, filter := .const true, order := [] },
    { fn := .max (.col 1), distinct := false, filter := .const true, order := [] } ]

/-- `AVG` is *not* decomposable in this model and the guard must refuse. -/
private def avgCall : AggCall :=
  { fn := .avg (.col 1), distinct := false, filter := .const true, order := [] }

/-- `DISTINCT` aggregates cannot be merged by re-aggregating the partials. -/
private def distinctSum : AggCall :=
  { fn := .sum (.col 1), distinct := true, filter := .const true, order := [] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : ruleId ∈ standardRegistry.rules.map (·.id) := by decide

/-- The two-phase rewrite is certified by `Grouping.run_unionAll_pushdown` and
`Optimizer.optimize` preserves validity, rows, and schemas across all strategies. -/
theorem sound :
    ruleId ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (spec : Grouping) (l r : List Table),
      spec.pushableThroughUnionAll = true →
      spec.finalRollup.run (spec.run (List.flatten l) ++ spec.run (List.flatten r)) =
        spec.run (List.flatten l ++ List.flatten r)) ∧
    (∀ (spec : Grouping) (xs ys : Table),
      spec.pushableThroughUnionAll = true →
      spec.finalRollup.run (spec.run xs ++ spec.run ys) = spec.run (xs ++ ys)) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request sample strategy true)),
      db.Conforms (request sample strategy true).sources →
      r.plan.validate (request sample strategy true).sources =
        (input sample).validate (request sample strategy true).sources ∧
      r.execute db backend = (input sample).eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, ?_, ?_, ?_⟩
  · intro spec l r h
    exact spec.run_unionAll_pushdown h (List.flatten l) (List.flatten r)
  · intro spec xs ys h
    exact spec.run_unionAll_pushdown h xs ys
  · intro strategy db backend r hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

/- Guard semantics: decomposable calls accept; AVG, DISTINCT, and grouping sets refuse. -/
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem guard_semantics :
    (groupSpec sample).pushableThroughUnionAll = true ∧
    (∀ c ∈ decomposableCalls, (groupSpec c).pushableThroughUnionAll = true) ∧
    (groupSpec avgCall).pushableThroughUnionAll = false ∧
    (groupSpec distinctSum).pushableThroughUnionAll = false ∧
    Grouping.pushableThroughUnionAll { keys := [.col 0], sets := some [[0]], calls := [sample] } = false ∧
    AggCall.decomposable avgCall = false ∧
    AggCall.decomposable sample = true := by
  decide

/- Explicit expected output rows for the `SUM` sample over `data`. -/
private def expectedSchema : Schema := [.number, .number]

private def expectedRows : List Table :=
  [ [[1, .null], [2, .null], [.null, .null], [4, .null]],
    [[1, .null], [2, .null], [2, .null], [1, .null], [.null, .null], [4, .null]],
    [[1, .null], [2, .null], [2, .null]] ]

/- Check that `opt.optimize` produces a valid plan preserving schema, rows, and cost ≤ baseline. -/
private def checkPlan (c : AggCall) (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let req := request c strategy enabled
  let some r := opt.optimize req | return false
  let costOK := if enabled then r.cost ≤ opt.objective (input c)
    else r.cost == opt.objective (input c) && r.plan == input c
  return costOK &&
    r.plan.validate sources == (input c).validate sources &&
    r.execute data == (input c).eval data &&
    r.execute dataEmpty == (input c).eval dataEmpty &&
    r.execute dataNullMeasures == (input c).eval dataNullMeasures

/- Regression theorem: guard checks, rule step transforms all decomposable calls,
   schemas are valid, and evaluation matches explicit `expectedRows`. -/
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem regression :
    (∀ c ∈ decomposableCalls, AggCall.decomposable c = true) ∧
    AggCall.decomposable avgCall = false ∧
    AggCall.decomposable distinctSum = false ∧
    (∀ c ∈ decomposableCalls,
      MultiRoot.step (partialGatherRule.toPass ruleId) (input c) != input c) ∧
    (input sample).validate sources =
      some [expectedSchema, expectedSchema, expectedSchema] ∧
    (expected sample).validate sources =
      some [expectedSchema, expectedSchema, expectedSchema] ∧
    (input sample).eval data = expectedRows ∧
    (expected sample).eval data = expectedRows := by
  decide

/- `AVG` is refused: the optimizer leaves the single-phase input unchanged. -/
#guard Id.run do
  let some r := opt.optimize (request avgCall .exact true) | return false
  let some p := opt.optimize (request avgCall .exact false) | return false
  return r.plan == input avgCall && p.plan == input avgCall &&
    r.execute data == (input avgCall).eval data

#guard decomposableCalls.all fun c => checkPlan c .exact true
#guard decomposableCalls.all fun c => checkPlan c (.bounded 1) true
#guard decomposableCalls.all fun c => checkPlan c (.hep 1) true
#guard decomposableCalls.all fun c => checkPlan c .exact false
#guard decomposableCalls.all fun c => checkPlan c (.bounded 1) false

/- Negative control: DISTINCT sum is not rewritten by `partialGatherRule`. -/
#guard MultiRoot.step (partialGatherRule.toPass ruleId) (input distinctSum) == input distinctSum

/- Negative control: AVG is not rewritten by `partialGatherRule`. -/
#guard MultiRoot.step (partialGatherRule.toPass ruleId) (input avgCall) == input avgCall

/- Boundary: the grouping-set near miss keeps a single phase and remains valid. -/
#guard Id.run do
  let gs : Grouping := { keys := [.col 0], sets := some [[0]], calls := [sample] }
  let m : MultiRoot := ⟨[.aggregate gs 0, .exchange .single 0, .union true 0 1,
    .scan "left", .scan "right"], [0, 2, 3]⟩
  return m.validate sources != none &&
    MultiRoot.step (partialGatherRule.toPass ruleId) m == m

/- Repeated root shares the scan result, preserving root count and multiplicity. -/
#guard Id.run do
  let m : MultiRoot := ⟨(input sample).graph, [0, 0]⟩
  let out := m.eval data
  return out.length == 2 &&
    out.head? == some [[1, .null], [2, .null], [.null, .null], [4, .null]] &&
    out[1]? == out[0]?

def evidence : Evidence :=
  ⟨"agg.two-phase", ``SummonDB.DAG.partialGatherRule, ``sound, ``Optimizer.optimize,
   ``regression,
   "Local decomposable aggregates on both UNION ALL branches before one exchange and final rollup over shared scans with repeated roots"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.AggTwoPhase
