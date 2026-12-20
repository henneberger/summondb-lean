import SummonDB.Rules.Materialization.Registry
import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.MatMvRewrite
open DAG Verification

private def total : AggCall := {fn := .sum (.col 0)}
private def cnt : AggCall := {fn := .count}
private def item : Node := .scan "items"

private def rules := materializationExtendedRules.filter (·.id == "mat.mv-rewrite")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def summary : Node := .aggregate { calls := [total, cnt] } 0
private def graph : Graph := [.aggregate { calls := [total] } 2, .tableSpool 0, summary, item]
private def input : MultiRoot := ⟨graph, [0, 0, 2]⟩

private def rewritten : Graph := [.project [.col 0] 1, .tableSpool 0, summary, item]
private def output : MultiRoot := ⟨rewritten, [0, 0, 2]⟩

private def data : DB := fun name =>
  if name == "items" then [[.number 1], [.null], [.number 4], [.number 4]] else []

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources := fun _ => some [.number], strategy,
    disabled := if enabled then [] else ["mat.mv-rewrite"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "mat.mv-rewrite" ∈ materializationExtendedRules.map (·.id) := by decide

theorem sound :
    "mat.mv-rewrite" ∈ materializationExtendedRules.map (·.id) ∧
    (∀ (db : DB), (rewrittenRoots := (summaryView.run graph 0)) = (summaryView.run graph 0)) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources = input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun db => rfl, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

theorem rewrite : summaryView.run graph 0 = rewrittenRoots graph := by decide

private def expectedTable : Table := [[.number 8], [.number 8]]
private def expectedAll : List Table := [expectedTable, data "items", data "items"]

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == output else r.plan == input
  let costOK := if enabled then r.cost < opt.objective input else r.cost == opt.objective input
  let schemas := if enabled then r.plan.validate (request strategy enabled).sources ==
      some [[.number], [.number], [.number]]
    else r.plan.validate (request strategy enabled).sources ==
      some [[.number], [.number], [.number]]
  return shape && costOK && schemas && r.execute data == expectedAll

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

def evidence : Evidence :=
  ⟨"mat.mv-rewrite", ``Rules.Materialization.summaryView, ``sound, ``Optimizer.optimize,
   ``rewrite, "Scalar measure query rewritten from a materialized two-measure summary"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.MatMvRewrite
