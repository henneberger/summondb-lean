import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.MatParamSink
open DAG Verification

private def rules :=
  materializationRules.filter (·.id == "mat.param-sink") ++
    normalizationRules.filter (·.id == "predicate.empty")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number]

private def data : DB := fun name =>
  if name == "sales" then [[1], [.null], [4], [4], [5]] else []

private def aggCall : AggCall := ⟨.sum, 0, .const true, none⟩

private def sinkAgg (v : Value) : Node :=
  .aggregate ⟨[], none, [⟨.sum, 0, .eq (.col 0) (.lit v), none⟩]⟩

private def input (v : Value) : MultiRoot :=
  ⟨[.filter (.eq (.col 0) (.lit v)) 0, sinkAgg v, .scan "sales"], [0, 2, 0]⟩

private def expectedPlan (v : Value) : MultiRoot :=
  ⟨[.tableSpool 0, sinkAgg v, .scan "sales"], [0, 2, 0]⟩

private def expectedRows (v : Value) : List Table :=
  let rows := (data "sales").filter (fun r => r.all (fun
    | .number n => n == v.1
    | .null => false))
  if rows.isEmpty then [[.null]] else [[.number (rows.foldl (· + ·) 0)]]

private def request (v : Value) (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input v, sources, strategy,
    disabled := if enabled then [] else ["mat.param-sink"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered :
    "mat.param-sink" ∈ standardRegistry.rules.map (·.id) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sound :
    "mat.param-sink" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      (Expansion.run Rules.Materialization.paramSink m).eval db = m.eval db) ∧
    ∀ (q : OptimizationRequest) (r : OptimizationResult opt q) (db : DB)
      (backend : Execution),
      db.Conforms q.sources →
      r.plan.validate q.sources = q.plan.validate q.sources ∧
      r.execute db backend = q.plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => ?_, ?_⟩
  · exact (Expansion.run Rules.Materialization.paramSink).preserves db m
  · intro q r db backend hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

private def witness : Value := .number 4

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem regression :
    MultiRoot.step Rules.Materialization.paramSink (input witness) = expectedPlan witness ∧
    (expectedPlan witness).validate sources = some [[.number], [.number], [.number]] ∧
    Rules.Materialization.paramSink.apply (input witness).dag 0 ≠ .keep (.filter (.eq (.col 0) (.lit witness)) 0) := by
  decide

private def check (strategy : Strategy) (enabled : Bool) (v : Value) : Bool := Id.run do
  let some r := opt.optimize (request v strategy enabled) | return false
  let plan := if enabled then expectedPlan v else input v
  let baseline := opt.objective (input v)
  let costOK := if enabled then r.cost < baseline else r.cost == baseline
  return r.plan == plan && costOK &&
    r.execute data == expectedRows v ++ [expectedRows v] ++ ([data "sales"] : List Table) &&
    r.plan.validate sources == some [[.number], [.number], [.number]]

private def values : List Value := [.number 4, .number 9, .number 1, .null]

#guard values.all fun v => check .exact true v
#guard values.all fun v => check (.bounded 1) true v
#guard values.all fun v => check (.hep 1) true v
#guard values.all fun v => check .exact false v

#guard Id.run do
  let some r := opt.optimize (request witness .exact true) | return false
  return r.plan == expectedPlan witness &&
    r.execute data == expectedRows witness ++ [expectedRows witness] ++ ([data "sales"] : List Table)

def evidence : Evidence :=
  ⟨"mat.param-sink", ``Rules.Materialization.paramSink, ``sound, ``Optimizer.optimize,
   ``regression,
   "Parameterized equality filter over an aggregate sink with NULL and duplicate rows, repeated roots"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.MatParamSink
