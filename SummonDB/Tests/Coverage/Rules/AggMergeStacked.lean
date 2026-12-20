import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.AggMergeStacked
open DAG Verification

private def rules := aggregateFamily.filter (·.id == "agg.merge-stacked")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 64 }, registry := (Registry.create rules).get (by decide) }

private def rows : DB := fun name =>
  if name == "emps" then [[1, 2], [1, 3], [1, .null], [2, 5], [2, 5], [3, 7], [3, .null]]
  else []

private def sources : Schemas := fun _ => some [.number, .number]

private def innerGrouping : Grouping :=
  { keys := [], sets := none, calls := [.sum (.col 1)] }

private def outerSum : Grouping := globalGroup [.sum (.col 0)]
private def outerMin : Grouping := globalGroup [.min (.col 0)]
private def outerMax : Grouping := globalGroup [.max (.col 0)]
private def outerAvg : Grouping := globalGroup [.avg (.col 0)]

private def stacked (g : Grouping) : Graph :=
  [.aggregate g 0, .aggregate innerGrouping 0, .scan "emps"]

private def probe : Graph := stacked outerSum

private def result (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := probe, sources, strategy,
    disabled := if enabled then [] else ["agg.merge-stacked"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "agg.merge-stacked" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "agg.merge-stacked" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (mergeStackedRule.run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (result strategy true)),
      db.Conforms (result strategy true).sources →
      r.plan.validate (result strategy true).sources = probe.validate (result strategy true).sources ∧
      r.execute db backend = probe.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => mergeStackedRule.sound db (by intro _ _; rfl) _, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

theorem rollup_sound (g : Grouping) (h : g ∈ [outerSum, outerMin, outerMax, outerAvg])
    (t : Table) :
    g.run (Grouping.run {calls := [ .sum (.col 1) ]} t) =
      Grouping.run {calls := [ .sum (.col 1) ]} t := by
  rcases h with rfl | rfl | rfl | rfl
  · exact mergeStacked_sound g (by decide) (.sum (.col 1)) t
  · exact mergeStacked_sound g (by decide) (.sum (.col 1)) t
  · exact mergeStacked_sound g (by decide) (.sum (.col 1)) t
  · exact mergeStacked_sound g (by decide) (.sum (.col 1)) t

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem regression :
    (MultiRoot.step mergeStackedRule (⟨stacked outerMin, [0, 1, 0]⟩ : MultiRoot)).plan =
      stacked innerGrouping ∧
    (stacked outerMin).validate sources = some [[.number], [.number], [.number]] ∧
    (stacked innerGrouping).validate sources = some [[.number], [.number]] := by decide

private def check (strategy : Strategy) (enabled : Bool) (g : Grouping) : Bool := Id.run do
  let base := stacked g
  let want := if enabled then stacked innerGrouping else base
  let req : OptimizationRequest :=
    { plan := base, sources, strategy, disabled := if enabled then [] else ["agg.merge-stacked"] }
  let some r := opt.optimize req | return false
  let costOK := if enabled then r.cost < opt.objective base else r.cost == opt.objective base
  return r.plan == want && costOK &&
    r.execute rows == base.eval rows &&
    r.plan.validate sources == base.validate sources

private def outerGroupings : List Grouping := [outerSum, outerMin, outerMax, outerAvg]

set_option maxHeartbeats 800000 in
#guard outerGroupings.all fun g => check .exact true g
#guard outerGroupings.all fun g => check (.bounded 1) true g
#guard outerGroupings.all fun g => check (.hep 1) true g
#guard outerGroupings.all fun g => check .exact false g

private def nearMiss (g : Grouping) : Graph :=
  [.aggregate g 0, .aggregate { keys := [.col 0], sets := none, calls := [.sum (.col 1)] } 0,
   .scan "emps"]

private def nearMissRequests : List OptimizationRequest :=
  [ { plan := nearMiss outerSum, sources, strategy := .exact,
      disabled := [] },
    { plan := [.aggregate outerSum 0, .aggregate { keys := [], sets := none,
        calls := [.sum (.col 1), .count] } 0, .scan "emps"], sources, strategy := .exact,
      disabled := [] },
    { plan := [.aggregate outerSum 0, .scan "emps"], sources, strategy := .exact, disabled := [] },
    { plan := [.aggregate { keys := [], sets := none, calls := [.count] } 0,
        .aggregate innerGrouping 0, .scan "emps"], sources, strategy := .exact, disabled := [] } ]

#guard nearMissRequests.all fun req =>
  !(opt.optimize req).isSome ||
    (opt.optimize req).any (fun r => r.plan == req.plan)

def evidence : Evidence :=
  ⟨"agg.merge-stacked", ``mergeStackedRule, ``sound, ``Optimizer.optimize, ``regression,
   "Global SUM, MIN, MAX and AVG over a scalar global SUM with NULL and duplicate rows, plus near misses"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.AggMergeStacked
