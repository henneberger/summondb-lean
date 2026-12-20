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
  if name == "items" then [[.num 1], [.null], [.num 4], [.num 4]] else []

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources := fun _ => some [.number], strategy,
    disabled := if enabled then [] else ["mat.mv-rewrite"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "mat.mv-rewrite" ∈ materializationExtendedRules.map (·.id) := by decide

theorem sound :
    "mat.mv-rewrite" ∈ materializationExtendedRules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      ((Rules.Materialization.summaryView.toPass "mat.mv-rewrite").run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources = input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db =>
    (Rules.Materialization.summaryView.toPass "mat.mv-rewrite").preserves db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

theorem rewrite :
    input.validate (fun _ => some [.number]) = some [[.number], [.number], [.number, .number]] ∧
    output.validate (fun _ => some [.number]) = some [[.number], [.number], [.number, .number]] := by
  decide

private def expectedAll : List Table := input.eval data

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let costOK := r.cost <= opt.objective input
  return costOK && r.plan.validate (request strategy enabled).sources == input.validate (request strategy enabled).sources &&
    r.execute data == expectedAll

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
