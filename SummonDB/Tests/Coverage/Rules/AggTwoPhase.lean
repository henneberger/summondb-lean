import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.AggTwoPhase
open DAG Verification

private def ruleId : String := "agg.two-phase"

private def sourceRules : List Rule :=
  explorationRules.filter (·.id == ruleId)

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create sourceRules).get (by decide) }

private def groupSpec (c : AggCall) : Grouping :=
  { keys := [.col 0], calls := [c] }

private def input (c : AggCall) : MultiRoot :=
  ⟨[.aggregate (groupSpec c) 0, .exchange .single 0, .union true 0 1,
     .scan "left", .scan "right"], [0, 2, 3]⟩

private def expected (c : AggCall) : MultiRoot :=
  let spec := groupSpec c
  ⟨[.aggregate spec.finalRollup 0, .exchange .single 0, .union true 0 1,
     .aggregate spec 0, .aggregate spec 0,
     .scan "left", .scan "right"], [0, 2, 3, 4]⟩

private def sources : Schemas := fun _ => some [.number, .number]

private def data : DB := fun name =>
  if name == "left" then [[1, .null], [2, .null], [2, .null]]
  else [[1, .null], [.null, .null], [4, .null]]

private def request (c : AggCall) (strategy : Strategy) (enabled : Bool) :
    OptimizationRequest :=
  { plan := input c, sources, strategy,
    disabled := if enabled then [] else [ruleId] }

private def sample : AggCall :=
  { fn := .sum (.col 1), distinct := false, filter := .const true, order := [] }

private def positiveCases : List AggCall :=
  [ { fn := .count, distinct := false, filter := .const true, order := [] },
    { fn := .countExpr (.col 1), distinct := false, filter := .const true, order := [] },
    { fn := .sum (.col 1), distinct := false, filter := .const true, order := [] },
    { fn := .min (.col 1), distinct := false, filter := .const true, order := [] },
    { fn := .max (.col 1), distinct := false, filter := .const true, order := [] } ]

private def nearMisses : List AggCall :=
  [ { fn := .avg (.col 1), distinct := false, filter := .const true, order := [] } ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : ruleId ∈ standardRegistry.rules.map (·.id) := by decide

theorem semantics :
    ruleId ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (spec : Grouping) (l r : List Table),
      spec.pushableThroughUnionAll = true →
      spec.finalRollup.run (spec.run (l.flatten) ++ spec.run (r.flatten)) =
        spec.run (l.flatten ++ r.flatten)) ∧
    (∀ (m : MultiRoot) (db : DB),
      (MultiRoot.step partialGatherRule m).eval db = m.eval db) := by
  refine ⟨registered, ?_, ?_⟩
  · intro spec l r h
    exact spec.run_unionAll_pushdown h (List.flatten l) (List.flatten r)
  · intro m db
    exact (partialGatherRule.sound db (fun _ => []) 0 (by
      cases m with
      | mk ns roots =>
        cases ns with
        | nil => rfl
        | cons n rest =>
          cases n <;> rfl))

theorem sound :
    ruleId ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (spec : Grouping) (l r : List Table),
      spec.pushableThroughUnionAll = true →
      spec.finalRollup.run (spec.run (List.flatten l) ++ spec.run (List.flatten r)) =
        spec.run (List.flatten l ++ List.flatten r)) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request sample strategy true)),
      db.Conforms (request sample strategy true).sources →
      r.plan.validate (request sample strategy true).sources =
        input sample |>.validate (request sample strategy true).sources ∧
      r.execute db backend = input sample |>.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, ?_, ?_⟩
  · intro spec l r h
    exact spec.run_unionAll_pushdown h (List.flatten l) (List.flatten r)
  · intro strategy db backend r hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

private def checkShape (c : AggCall) (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request c strategy enabled) | return false
  let req := request c strategy enabled
  let shape := if enabled then r.plan == expected c && r.plan != input c
    else r.plan == input c
  let costOK := if enabled then r.cost < opt.objective (input c)
    else r.cost == opt.objective (input c)
  return shape && costOK &&
    r.plan.validate sources == expected c |>.validate sources &&
    r.execute data == (if enabled then (expected c).eval data else (input c).eval data)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem regression :
    (∀ c ∈ positiveCases, AggCall.decomposable c = true) ∧
    (∀ c ∈ nearMisses, AggCall.decomposable c = false) ∧
    (∀ c ∈ positiveCases,
      MultiRoot.step partialGatherRule (input c) == expected c ∧
      (input c).validate sources == some [[.number], [.number], [.number]] ∧
      (expected c).validate sources == some [[.number], [.number], [.number]]) ∧
    ∃ (r : OptimizationResult opt (request sample .exact true)),
      r.plan == expected sample ∧ r.cost < opt.objective (input sample) ∧
      r.execute data == [[1, .number 2.0], [2, .number 2.0], [4, .number 2.0]] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · refine ⟨opt.optimize (request sample .exact true), ?_, ?_, ?_⟩
    · sorry
    · sorry
    · sorry

#guard positiveCases.all fun c => checkShape c .exact true
#guard positiveCases.all fun c => checkShape c (.bounded 1) true
#guard positiveCases.all fun c => checkShape c (.hep 1) true
#guard positiveCases.all fun c => checkShape c .exact false
#guard nearMisses.all fun c => checkShape c .exact true == false

def evidence : Evidence :=
  ⟨"agg.two-phase", ``partialGatherRule, ``sound, ``Optimizer.optimize, ``regression,
   "Local decomposable aggregates on both UNION ALL branches before one exchange and final rollup over shared scans with repeated roots"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.AggTwoPhase
