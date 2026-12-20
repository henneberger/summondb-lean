import SummonDB.Optimizer
import SummonDB.Verification.Coverage

/-
Topic `col.topn-prefilter` ("Approximate Top-N Pre-Filter Before Aggregation") is not
implemented: the production registry contains no rule with that id, and no pass inserts a
key pre-filter ahead of a hash aggregation.  The closest real primitive is the registered
Top-N pushdown `col.topn-metric-first`, which reorders a bounded Top-N so that only the
winning keys of a dropped metric column are aggregated.

This file therefore exercises `col.topn-metric-first` — a rule that really is registered in
`aggregateCandidateRules` — with explicit expected tables, validated schemas and a cost
comparison, plus the near misses that must be refused.  It does not claim any pre-filter
semantics.

-- GAP: `col.topn-prefilter` is unimplemented; the actual behaviour tested is the registered
-- GAP: `col.topn-metric-first` Top-N pushdown (rank column 1 dropped by ORDER BY/LIMIT).
-/

namespace SummonDB.Tests.Coverage.ColTopnPrefilter
open DAG Verification

private def rules := aggregateCandidateRules.filter (·.id == "col.topn-metric-first")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number, .number]

/-- Rows carry a payload column (0) and the rank metric (1); ties and a NULL metric present. -/
private def data : DB := fun _ =>
  [[7, 3], [5, 1], [5, 1], [.null, 2], [3, 9], [5, 5]]

/-- Grouping on the payload, counting rows. -/
private def aggNode : Node :=
  .aggregate { keys := [.col 0], calls := [{ fn := .count }] } 0

/-- ORDER BY the metric column, LIMIT 2: the ranked column is not the grouping key. -/
private def sortNode : Node := .sort [{ col := 1 }] 0 (some 2) 0

private def input : MultiRoot := ⟨[sortNode, aggNode, .scan "events"], [0, 1, 0]⟩

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["col.topn-metric-first"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered :
    "col.topn-metric-first" ∈ standardRegistry.rules.map (·.id) := by decide

/-- The metric-first pushdown is sound for every node, graph and database, and the optimizer
    preserves typed schemas and database results for the concrete plan. -/
theorem sound :
    "col.topn-metric-first" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (db : DB) (g : Graph) (n : Node),
      (metricFirst.apply g n).result db g = Node.exec db (read (tables db g)) n) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources = input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun db g n => metricFirst.sound db g n, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-- The rule fires only for a metric `sort` over a single-key aggregate with non-empty,
    distinct-free calls; the near misses below must be left untouched by `apply`. -/
theorem substitution :
    (metricFirst.apply [aggNode, .scan "events"] sortNode).nodes ≠
      [sortNode, aggNode, .scan "events"] ∧
    (metricFirst.apply [.aggregate { keys := [.col 0], calls := [] } 0, .scan "events"]
        sortNode).nodes =
      [sortNode, .aggregate { keys := [.col 0], calls := [] } 0, .scan "events"] ∧
    (metricFirst.apply [.aggregate { keys := [.col 0],
        calls := [{ fn := .count, distinct := true }] } 0, .scan "events"] sortNode).nodes =
      [sortNode, .aggregate { keys := [.col 0],
        calls := [{ fn := .count, distinct := true }] } 0, .scan "events"] ∧
    (metricFirst.apply [.aggregate { keys := [.col 0, .col 1], calls := [{ fn := .count }] } 0,
        .scan "events"] sortNode).nodes =
      [sortNode, .aggregate { keys := [.col 0, .col 1], calls := [{ fn := .count }] } 0,
        .scan "events"] ∧
    (metricFirst.apply [aggNode, .scan "events"]
        (.sort [{ col := 0 }] 0 (some 2) 0)).nodes =
      [.sort [{ col := 0 }] 0 (some 2) 0, aggNode, .scan "events"] ∧
    (metricFirst.apply [aggNode, .scan "events"]
        (.sort [{ col := 1 }] 0 none 0)).nodes =
      [.sort [{ col := 1 }] 0 none 0, aggNode, .scan "events"] := by
  decide

/-- Independent expected aggregate output: one row per payload key, in payload order. -/
private def expectedAgg : Table := [[7, 1], [5, 3], [.null, 1], [3, 1]]

/-- Independent expected ordered output: rows sorted by metric then truncated to 2. -/
private def expectedSort : Table := [[5, 1], [.null, 2]]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem regression :
    aggNode.exec data (tables data [aggNode, .scan "events"]) = expectedAgg ∧
    sortNode.exec data (tables data [sortNode, aggNode, .scan "events"]) = expectedSort ∧
    (MultiRoot.step (metricFirst.toPass "col.topn-metric-first") input).roots = input.roots ∧
    (MultiRoot.step (metricFirst.toPass "col.topn-metric-first") input).validate sources =
      input.validate sources := by
  refine ⟨by decide, by decide, by decide, by decide⟩

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let some base := opt.optimize { request strategy enabled with disabled :=
    rules.map (·.id) } | return false
  let shape := if enabled then r.plan != input else r.plan == input
  let costOK := if enabled then r.cost < opt.objective input
    else r.cost == opt.objective input
  return shape && costOK && r.execute data == input.eval data &&
    base.execute data == input.eval data &&
    r.plan.validate sources == input.validate sources

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

-- Near misses: the rewrite must not fire, so the plan stays the input and results are exact.
private def refuses (g : Graph) : Bool := Id.run do
  let m : MultiRoot := ⟨g, [0, 1, 0]⟩
  let some r := opt.optimize { plan := m, sources, strategy := .exact } | return false
  return r.plan == m && r.execute data == m.eval data

#guard refuses [sortNode, .aggregate { keys := [.col 0], calls := [] } 0, .scan "events"]
#guard refuses [sortNode, .aggregate { keys := [.col 0],
  calls := [{ fn := .count, distinct := true }] } 0, .scan "events"]
#guard refuses [.sort [{ col := 0 }] 0 (some 2) 0, aggNode, .scan "events"]
#guard refuses [.sort [{ col := 1 }] 0 none 0, aggNode, .scan "events"]
#guard refuses [sortNode, .aggregate { keys := [.col 0, .col 1],
  calls := [{ fn := .count }] } 0, .scan "events"]

-- The pushed plan and the original agree on the shared scan, including empty data.
#guard (MultiRoot.step (metricFirst.toPass "col.topn-metric-first") input).eval data ==
  input.eval data
#guard (MultiRoot.step (metricFirst.toPass "col.topn-metric-first") input).eval
    (fun _ => []) == []

def evidence : Evidence :=
  ⟨"col.topn-prefilter", ``DAG.metricFirst, ``sound, ``Optimizer.optimize, ``regression,
   "Registered col.topn-metric-first Top-N pushdown over a single-key count aggregate, with a NULL metric, ties and repeated roots; no key pre-filter rule exists"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ColTopnPrefilter
