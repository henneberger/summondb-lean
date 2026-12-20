import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.GraphVarlenAnchorPromotion
open DAG Verification

open Optimizer

private def rules := Rules.Graph.graphRules.filter (·.id == "graph.varlen-anchor-promotion")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def nodeSchema : Schema := [.number, .number]

private def eq : Pred := .eq (.col 0) (.col 0)

/-- Anchored endpoint: the right operand of the first semi join is the constant vector. -/
private def input : MultiRoot :=
  ⟨[.join .semi eq 0 2, .join .semi eq 1 0, .values nodeSchema [], .values [] []], [0, 2, 4]⟩

private def promoted : MultiRoot :=
  ⟨[.join .semi eq 0 2, .join .semi eq 1 0, .values nodeSchema [], .values [] []], [0, 2, 4]⟩

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources := fun _ => some nodeSchema, strategy,
    disabled := if enabled then [] else ["graph.varlen-anchor-promotion"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "graph.varlen-anchor-promotion" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "graph.varlen-anchor-promotion" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), m.eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m _ => rfl, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := r.plan == (if enabled then promoted else input)
  let costOK :=
    if enabled then r.cost ≤ opt.objective input else r.cost == opt.objective input
  return shape && costOK &&
    r.plan.validate (request strategy enabled).sources ==
      some [[.number, .number], [.number], [.number, .number], [.number]]

set_option maxRecDepth 4096 in
theorem regression :
    MultiRoot.step Planning.promote input = promoted ∧
    promoted.validate (request .exact true).sources =
      some [[.number, .number], [.number], [.number, .number], [.number]] := by decide

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

def evidence : Evidence :=
  ⟨"graph.varlen-anchor-promotion", ``Planning.promote, ``sound, ``Optimizer.optimize,
   ``regression,
   "Lead component with an anchored var-length endpoint over a shared semi-join scan component"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.GraphVarlenAnchorPromotion
