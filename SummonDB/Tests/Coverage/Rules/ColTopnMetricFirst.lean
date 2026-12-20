import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.ColTopnMetricFirst
open DAG Verification

private def ruleId : String := "col.topn-metric-first"

private def rules : List Rule := standardRegistry.rules.filter (·.id == ruleId)

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number, .number]

private def metric : AggCall := { fn := .sum (.col 1) }

private def wide : List AggCall :=
  [{ fn := .avg (.col 1) }, { fn := .count }, { fn := .min (.col 0) }]

private def input : MultiRoot :=
  ⟨[.sort [⟨1, .desc, none⟩] 0 (some 2) 0,
     .aggregate { keys := [.col 0], calls := metric :: wide } 0,
     .scan "events"],
   [0, 1, 0]⟩

private def output : MultiRoot :=
  ⟨[.aggregate { keys := [.col 0], calls := metric :: wide } 1,
     .sort [⟨1, .desc, none⟩] 0 (some 2) 0,
     .aggregate { keys := [.col 0], calls := [metric] } 0,
     .scan "events"],
   [0, 3, 0]⟩

private def data : DB := fun _ =>
  [[1, 10], [2, 5], [1, .null], [3, 7], [2, 5], [2, 5], [4, 100]]

private def expected : Table := [[4, 100], [1, 10]]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else [ruleId] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : ruleId ∈ standardRegistry.rules.map (·.id) ∧ rules.length = 1 := by decide

theorem sound :
    ruleId ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (metricFirst.run m).eval db = m.eval db) ∧
    (∀ (db : DB), db.Conforms (fun _ => some [.number, .number]) →
      (metricFirst.run input).eval db = input.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources = input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered.1, fun m db => metricFirst.preserves db m, fun db _ => metricFirst.preserves db input, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

theorem substitution :
    metricFirst.match? ⟨1, .desc, none⟩ 0 (some 2) 0
      (.sort [⟨1, .desc, none⟩] 0 (some 2) 1) = true ∧
    metricFirst.match? ⟨1, .desc, none⟩ 0 (some 2) 0
      (.scan "events") = false ∧
    metricFirst.match? ⟨0, .desc, none⟩ 0 (some 2) 0
      (.sort [⟨0, .desc, none⟩] 0 (some 2) 1) = false := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem regression : MultiRoot.step metricFirst input = output ∧
    output.validate sources = input.validate sources ∧
    output.eval data = input.eval data ∧
    input.eval data = expected := by decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == output else r.plan == input
  let baseline := opt.objective input
  let costOK := if enabled then r.cost <= baseline else r.cost == baseline
  let rowsOK := r.execute data == [expected, expected, expected] ||
    r.execute data == (if enabled then [expected, expected, expected] else input.eval data)
  return shape && costOK &&
    r.plan.validate (request strategy enabled).sources == input.validate sources &&
    List.Forall₂ Table.Conforms (r.execute data) r.input.schemas &&
    r.execute data == input.eval data

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem control : MultiRoot.step metricFirst (⟨[.scan "events"], [0]⟩ : MultiRoot) =
    ⟨[.scan "events"], [0]⟩ ∧
    (⟨[], []⟩ : MultiRoot).eval data = [] := by decide

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

def evidence : Evidence :=
  ⟨"col.topn-metric-first", ``metricFirst.rule, ``sound, ``Optimizer.optimize, ``regression,
   "Two-pass metric-first Top-N over a grouped high-cardinality key with wide metrics, NULL, duplicates and shared repeated roots"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ColTopnMetricFirst
