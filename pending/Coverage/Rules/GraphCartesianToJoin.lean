import SummonDB.Rules.Graph.Registry
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.GraphCartesianToJoin
open DAG Verification SummonDB.Rules.Graph

private def ruleId : String := "graph.cartesian-to-join"

private def rules := graphRules.filter (·.id == ruleId)

private def opt : Optimizer :=
  { stats := { rows := fun _ => 250, selectivity := fun _ => 32 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun name =>
  if name == "tags" then some [.scalar .text] else some [.number]

private def data : DB := fun name =>
  match name with
  | "people" => [[1], [2], [.null], [2], [7]]
  | "companies" => [[2], [7], [.null], [2]]
  | _ => []

private def product : MultiRoot :=
  ⟨[.calc (.eq (.col 0) (.col 1)) [.col 0, .col 1] 0,
    .join .inner (.const true) 0 1,
    .scan "people",
    .scan "companies"],
   [0, 2, 3]⟩

private def literalEq : MultiRoot :=
  ⟨[.calc (.eq (.lit 1) (.lit 1)) [] 0,
    .join .inner (.const true) 0 1,
    .scan "people",
    .scan "companies"],
   [0, 2, 3]⟩

private def request (input : MultiRoot) (strategy : Strategy) (enabled : Bool) :
    OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else [ruleId] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered : ruleId ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    ruleId ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      MultiRoot.eval db ((Patterns.cartesian.toPass ruleId).run m) = MultiRoot.eval db m) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request product strategy true)),
      db.Conforms (request product strategy true).sources →
      r.plan.validate (request product strategy true).sources =
        product.validate (request product strategy true).sources ∧
      r.execute db backend = product.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => (Patterns.cartesian.toPass ruleId).preserves db m, ?_⟩
  intro strategy db backend r hd
  exact ⟨r.typed, r.execute_correct db backend, r.execute_typed hd backend⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem regression :
    (Patterns.cartesian.toPass ruleId).run product ≠ product ∧
    (Patterns.cartesian.toPass ruleId).run literalEq = literalEq ∧
    MultiRoot.validate sources ((Patterns.cartesian.toPass ruleId).run product) =
      MultiRoot.validate sources product ∧
    MultiRoot.eval data ((Patterns.cartesian.toPass ruleId).run product) =
      MultiRoot.eval data product := by
  refine ⟨by decide, by decide, by decide, by decide⟩

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r1 := opt.optimize (request product strategy enabled) | return false
  let some r2 := opt.optimize (request literalEq strategy enabled) | return false
  return r1.execute data == product.eval data &&
    r1.plan.validate sources == product.validate sources &&
    r2.plan == literalEq &&
    r2.execute data == literalEq.eval data &&
    (if enabled then true else r1.plan == product)

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

def evidence : Evidence :=
  ⟨ruleId, ``Patterns.cartesian, ``sound, ``Optimizer.optimize, ``regression,
   "Cartesian product with a cross-component equality rewritten to an equi-join; literal near miss, NULL and duplicate rows"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.GraphCartesianToJoin
