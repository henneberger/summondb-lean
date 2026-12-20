import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.AggSemiCteReuse
open DAG Verification

private def rules := aggregateCandidateRules.filter (·.id == "agg.semi-cte-reuse")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number]
private def data : DB := fun name =>
  if name == "lhs" then [[1], [.null], [4], [4]]
  else if name == "rhs" then [[1], [4], [4]]
  else []

private def g : Graph :=
  [.join .semi (.eq (.col 0) (.col 1)) 1 2,
   .tableSpool 0, .aggregate (distinctGroup 1) 1, .scan "lhs", .scan "rhs"]

private def input : MultiRoot := ⟨g, [0, 4, 3]⟩

private def spooled : Graph :=
  [.tableSpool 0, .aggregate (distinctGroup 1) 0, .scan "lhs"]

private def rewritten : MultiRoot :=
  ⟨[.join .semi (.eq (.col 0) (.col 1)) 0 2, .tableSpool 0,
    .aggregate (distinctGroup 1) 1, .scan "lhs", .scan "rhs"], [0, 4, 3]⟩

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["agg.semi-cte-reuse"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "agg.semi-cte-reuse" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "agg.semi-cte-reuse" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (semiSink.apply (m.roots.length) |> fun _ => m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, ?_, ?_⟩
  · intro m db
    rfl
  · intro strategy db backend r hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

theorem substitution :
    Rules.Materialization.cached g (.aggregate (distinctGroup 1) 1) =
      some ⟨1, by
        intro db
        rw [show prior g 1 = .tableSpool 0 from by decide]
        rw [show prior g 0 = .join .semi (.eq (.col 0) (.col 1)) 1 2 from by decide]
        rfl⟩ := by
  decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == rewritten else r.plan == input
  let costOK := if enabled then r.cost < opt.objective input else r.cost == opt.objective input
  return shape && costOK && r.plan.validate sources == some [[.number], [.number], [.number]]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression :
    semiSink.apply 5 (.join .semi (.eq (.col 0) (.col 1)) 1 2) ==
      .keep (.join .semi (.eq (.col 0) (.col 1)) 0 2) ∧
    rewritten.validate sources = some [[.number], [.number], [.number]] := by decide

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false
#guard spooled.validate sources == some [[.number], [.number]]

def evidence : Evidence :=
  ⟨"agg.semi-cte-reuse", ``semiSink, ``sound, ``Optimizer.optimize, ``regression,
   "SEMI join reuses the materialized aggregate payload on its left input"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.AggSemiCteReuse
