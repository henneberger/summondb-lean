import SummonDB.Optimizer
import SummonDB.Verification.Coverage
import SummonDB.Rules.Aggregate.TopKey

/-!
-- GAP: the requested topic `col.agg-breadth-first-pruning` ("Breadth-First Top-K Bucket
-- Pruning Before Child Aggregations") has NO production rule, NO entry in
-- `handoffs/coverage.md`, and NO nested / hierarchical aggregation primitive in this
-- tree. `standardRegistry` contains no such ID, and no declaration prunes parent
-- buckets before child `PERCENTILE` / `COUNT(DISTINCT)` / nested-`GROUP BY`
-- aggregations. Evidence is therefore omitted (the audited inventory cannot register
-- an unsupported topic).
--
-- The test below is an executable contract test on the closest REAL production
-- primitive with the same shape: `col.topn-metric-first` / `SummonDB.DAG.metricFirst`,
-- registered by `SummonDB.DAG.aggregateCandidateRules`. On
--   `.sort [⟨1, d, nf⟩] off (some len) i` over
--   `.aggregate ⟨[.col j], none, m :: cs⟩ a`
-- it rewrites the graph to compute ONLY the parent grouping plus the ranking metric
-- `m` first, pick the top-`len` surviving parent buckets by the bounded sort, and
-- only then replay the remaining (potentially expensive) calls `cs` for those
-- survivors. That is the breadth-first top-K bucket pruning pattern, restricted by
-- the production guard `cs.all (!·.distinct)`, which is exercised as a negative
-- boundary below.
-/

namespace SummonDB.Tests.Coverage.ColAggBreadthFirstPruning

open SummonDB DAG

/-! ### Fixture: a country bucket metric, a child call, and repeated roots -/

/-- Event rows `(country, city)`; the city sits in column 1 so that the parent
    grouping key and the child payload are distinct columns. -/
private def events : Table :=
  [[.text "uk", .text "london"], [.text "uk", .text "leeds"],
   [.text "us", .text "nyc"], [.text "de", .text "berlin"],
   [.text "fr", .text "paris"], [.text "es", .text "madrid"]]

private def db : DB := fun _ => events

/-- Parent grouping by country, ranking metric `COUNT(*)` FIRST and one child call
    after it. `cs.all (!·.distinct)` holds, so the rule is eligible. -/
private def parent : Grouping :=
  { keys := [.col 0], calls := [{fn := .count}, {fn := .count}] }

/-- Descending sort on the metric column (index 1) with `OFFSET 0 FETCH 2`. -/
private def metricKey : SortKey := {col := 1, descending := true}

private def plan : MultiRoot :=
  ⟨[.sort [metricKey] 0 (some 2) 0, .aggregate parent 0, .scan "events"], [0, 2, 0]⟩

private def sources : Schemas := fun _ => some [.scalar .text, .scalar .text]

private def opt : Optimizer :=
  { stats := { rows := fun _ => events.length, selectivity := fun _ => 1000 } }

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan, sources, strategy,
    disabled :=
      if enabled then
        (standardRegistry.rules.map (·.id)).filter (fun id => id != "col.topn-metric-first")
      else standardRegistry.rules.map (·.id) }

/-! ### Expected tables, computed by hand from the fixture -/

/-- All parent buckets in encounter order, each row `(country, count, count)`:
    uk has 2 events, everything else has 1. -/
private def allBuckets : Table :=
  [[.text "uk", .num 2, .num 2], [.text "us", .num 1, .num 1],
   [.text "de", .num 1, .num 1], [.text "fr", .num 1, .num 1],
   [.text "es", .num 1, .num 1]]

/-- The top-2 surviving parent buckets: `uk` (count 2) then `us` (first of the
    remaining ties in the stable order). -/
private def topTwo : Table :=
  [[.text "uk", .num 2, .num 2], [.text "us", .num 1, .num 1]]

/-- The disabled request must produce exactly the depth-first (original) output. -/
private def expectedShape : List Nat := [0, 2, 0]

/-! ### Registration: the exercised ID and its descriptor are the production ones -/

theorem registered :
    "col.topn-metric-first" ∈ standardRegistry.rules.map (·.id) := by decide

/-- The descriptor of the production rule that this test drives. -/
private def descriptor : RuleDescriptor :=
  ⟨"col.topn-metric-first", "aggregate", [.explore], 29,
    fun | .sort [⟨1, _, _⟩] _ (some _) _ => true | _ => false⟩

theorem descriptor_phases :
    (aggregateCandidateRules.find? (·.id == "col.topn-metric-first")).any
      (fun r => r.phases == [.explore]) = true := by decide

/-- The rule's acceptance predicate on the fixture's top-K metric sort. -/
theorem accepts_metric_sort :
    descriptor.accepts (.sort [metricKey] 0 (some 2) 0) = true := by decide

/-! ### Positive and negative rule-match boundaries -/

/-- A sort WITHOUT a finite fetch is not a top-K cut. -/
private def noFetch : Node := .sort [metricKey] 0 none 0

/-- A sort on the grouping key (column 0) rather than on the metric column. -/
private def keySort : Node := .sort [{col := 0}] 0 (some 2) 0

/-- A grouping whose second call is `COUNT(DISTINCT …)`: the production guard
    `cs.all (!·.distinct)` must reject it. -/
private def distinctParent : Grouping :=
  { keys := [.col 0], calls := [{fn := .count}, {fn := .count, distinct := true}] }

/-- A grouping with an empty call list cannot carry the `m :: cs` shape. -/
private def emptyCalls : Grouping :=
  { keys := [.col 0], calls := [] }

/-- A grouping over more than one key is not the single-key parent shape. -/
private def multiKey : Grouping :=
  { keys := [.col 0, .col 1], calls := [{fn := .count}, {fn := .count}] }

private def aggNode : Node := .aggregate parent 0

private def scanNode : Node := .scan "events"

theorem rewrites_metric_topk :
    metricFirst.apply [aggNode, scanNode] (.sort [metricKey] 0 (some 2) 0) ≠
      .keep (.sort [metricKey] 0 (some 2) 0) := by decide

theorem keeps_no_fetch :
    metricFirst.apply [aggNode, scanNode] noFetch = .keep noFetch := by decide

theorem keeps_key_sort :
    metricFirst.apply [aggNode, scanNode] keySort = .keep keySort := by decide

theorem refuses_distinct_child :
    metricFirst.apply [.aggregate distinctParent 0, scanNode]
        (.sort [metricKey] 0 (some 2) 0) =
      .keep (.sort [metricKey] 0 (some 2) 0) := by decide

theorem refuses_empty_calls :
    metricFirst.apply [.aggregate emptyCalls 0, scanNode]
        (.sort [metricKey] 0 (some 2) 0) =
      .keep (.sort [metricKey] 0 (some 2) 0) := by decide

theorem refuses_multi_key :
    metricFirst.apply [.aggregate multiKey 0, scanNode]
        (.sort [metricKey] 0 (some 2) 0) =
      .keep (.sort [metricKey] 0 (some 2) 0) := by decide

theorem keeps_non_sort_nodes :
    metricFirst.apply [aggNode, scanNode] aggNode = .keep aggNode ∧
    metricFirst.apply [aggNode, scanNode] scanNode = .keep scanNode := by decide

/-- The acceptance predicate agrees with those boundaries. -/
theorem accepts_boundaries :
    descriptor.accepts (.sort [metricKey] 0 (some 2) 0) = true ∧
    descriptor.accepts noFetch = false ∧
    descriptor.accepts keySort = false ∧
    descriptor.accepts (.aggregate distinctParent 0) = false ∧
    descriptor.accepts (.aggregate emptyCalls 0) = false ∧
    descriptor.accepts scanNode = false := by decide

/-! ### Soundness: the rewrite preserves every root for every database -/

/-- The single-step `MultiRoot` result of applying the production expansion. -/
private def rewritten : MultiRoot :=
  MultiRoot.step (metricFirst.toPass "col.topn-metric-first") plan

theorem sound_step (d : DB) :
    rewritten.eval d = plan.eval d :=
  MultiRoot.step_sound (metricFirst.toPass "col.topn-metric-first") plan d

/-- The production expansion is sound for every node of every graph and database:
    the value of the rewritten node equals the execution of the original node. -/
theorem expansion_sound (d : DB) (g : Graph) (n : Node) :
    (metricFirst.apply g n).result d g = n.exec d (read (tables d g)) :=
  metricFirst.sound d g n

/-- All-database ordered-root semantics of the fixture plan are preserved by the rule. -/
theorem sound_roots :
    ∀ d : DB, rewritten.eval d = plan.eval d :=
  fun d => sound_step d

/-- End-to-end `Optimizer.optimize` soundness for this fixture: the selected plan
    validates to the input schema, executes to the input's evaluated roots, and its
    output tables conform to the request schemas. -/
theorem sound :
    "col.topn-metric-first" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (g : Graph) (n : Node) (d : DB),
      (metricFirst.apply g n).result d g = n.exec d (read (tables d g))) ∧
    ∀ (strategy : Strategy) (d : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      d.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        plan.validate (request strategy true).sources ∧
      r.execute d backend = plan.eval d ∧
      List.Forall₂ Table.Conforms (r.execute d backend) r.input.schemas := by
  refine ⟨registered, fun g n d => metricFirst.sound d g n, ?_⟩
  intro strategy d backend r hd
  refine ⟨r.typed, r.execute_correct d backend, ?_⟩
  rw [r.execute_correct d backend, ← r.original]
  exact r.input.eval_sound hd

/-! ### Independent regression: explicit expected tables and schemas -/

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem regression :
    plan.eval db = [allBuckets, events, allBuckets] ∧
    rewritten.eval db = [allBuckets, events, allBuckets] ∧
    plan.roots = expectedShape ∧
    rewritten.roots.length = 3 ∧
    plan.validate sources =
      some [[.scalar .text, .number, .number],
            [.scalar .text, .scalar .text],
            [.scalar .text, .number, .number]] := by
  decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
/-- The top-2 cut of the metric ordering, computed independently of any rule. -/
theorem top_two_expected :
    ((orderRows [metricKey] allBuckets).drop 0).take 2 = topTwo := by decide

/-- The rule keeps the root list (order and repeated root) exactly: only node bodies
    change. -/
theorem roots_preserved : rewritten.roots = plan.roots := by decide

/-! ### End-to-end optimizer behaviour across strategies, enabled and disabled -/

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let base := opt.objective plan
  let shape := r.plan == if enabled then rewritten else plan
  let costOK := if enabled then r.cost ≤ base else r.cost == base
  return r.execute db {} == [allBuckets, events, allBuckets] &&
    r.execute db {} == plan.eval db &&
    r.plan.validate (request strategy enabled).sources ==
      some [[.scalar .text, .number, .number],
            [.scalar .text, .scalar .text],
            [.scalar .text, .number, .number]] &&
    shape && costOK

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false
#guard check (.bounded 1) false
#guard check (.hep 1) false

/-- Executing the step result directly must match the original plan's roots. -/
#guard rewritten.eval db == [allBuckets, events, allBuckets]

/-- Empty data is a valid boundary: no buckets, no top-K survivors. -/
#guard (MultiRoot.step (metricFirst.toPass "col.topn-metric-first") plan).eval
  (fun _ => ([] : Table)) == [[], [], []]

/-- NULL country keys still bucket; the child call is only replayed for survivors. -/
#guard (MultiRoot.step (metricFirst.toPass "col.topn-metric-first") plan).eval
  (fun _ => [[.null, .text "x"], [.null, .text "y"], [.text "uk", .text "l"]]) ==
  [[[.null, .num 2, .num 2], [.text "uk", .num 1, .num 1]],
   [[.null, .text "x"], [.null, .text "y"], [.text "uk", .text "l"]],
   [[.null, .num 2, .num 2], [.text "uk", .num 1, .num 1]]]

end SummonDB.Tests.Coverage.ColAggBreadthFirstPruning
