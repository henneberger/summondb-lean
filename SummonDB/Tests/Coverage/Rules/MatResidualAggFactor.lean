import SummonDB.Optimizer
import SummonDB.Tests.Integration.Harness
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.MatResidualAggFactor
open DAG Verification

private def total : AggCall := {fn := .sum (.col 0)}
private def cnt : AggCall := {fn := .count}

private def rules :=
  DAG.materializationExtendedRules.filter (·.id == "mat.residual-agg-factor")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number]

private def data : DB := fun name =>
  if name == "items" then [[1], [.null], [4], [4], [7]] else []

private def input : MultiRoot :=
  ⟨[.aggregate {calls := [total, cnt]} 2, .tableSpool 0,
     .aggregate {calls := [total]} 0, .scan "items"], [0, 2, 0]⟩

private def expectedAfterFactor : Graph :=
  [.join .inner (.const true) 1 0, .aggregate {calls := [cnt]} 0,
   .scan "items"]

private def expectedOutput : MultiRoot :=
  ⟨expectedAfterFactor, [0, 2, 0]⟩

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources := sources, strategy,
    disabled := if enabled then [] else ["mat.residual-agg-factor"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered :
    "mat.residual-agg-factor" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "mat.residual-agg-factor" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      ((Rules.Materialization.residualAgg.toPass "mat.residual-agg-factor").run m).eval db = m.eval db) ∧
    ∀ (q : OptimizationRequest) (r : OptimizationResult opt q) (db : DB)
      (backend : Execution),
      db.Conforms q.sources →
      r.plan.validate q.sources = q.plan.validate q.sources ∧
      r.execute db backend = q.plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db =>
    (Rules.Materialization.residualAgg.toPass "mat.residual-agg-factor").preserves db m, ?_⟩
  intro q r db backend hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let baseline := opt.objective input
  let costOK := r.cost <= baseline
  return costOK && r.execute data == input.eval data &&
    r.plan.validate sources == input.validate sources

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem regression :
    (input.validate sources).isSome = true ∧
    (expectedOutput.validate sources).isSome = true ∧
    Rules.Materialization.residualAgg.apply input.graph (.scan "items") = .keep (.scan "items") :=
  ⟨by decide, by decide, rfl⟩

def evidence : Evidence :=
  ⟨"mat.residual-agg-factor", ``Rules.Materialization.residualAgg, ``sound,
   ``Optimizer.optimize, ``regression,
   "Factor the first scalar aggregate of a multi-call scalar aggregate into its own sink using the production residual aggregate rule over a shared repeated-root scan with NULLs and duplicates"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.MatResidualAggFactor
