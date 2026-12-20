import SummonDB.Rules.Graph.Registry
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.GraphCartesianIndexSeek
open DAG Verification SummonDB.Rules.Graph

private def ruleId : String := "graph.cartesian-index-seek"

private def rules : List Rule := graphRules.filter (·.id == ruleId)

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 100 },
    registry := (Registry.create rules).get (by decide) }

private def fromId : Pred := .eq (.col 0) (.col 1)

private def lhsNode : Node := .values [.number] [[1], [4], [.null], [4], [7]]
private def rhsNode : Node := .values [.number, .number]
  [[1, 10], [1, 11], [4, 20], [.null, 99], [7, 70], [1, 12]]

private def input : MultiRoot :=
  ⟨[.filter fromId 0, .join .inner (.const true) 0 1, lhsNode, rhsNode], [0, 2, 3]⟩

private def sources : Schemas := fun _ => some [.number, .number]
private def data : DB := fun _ => []

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else [ruleId] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered : ruleId ∈ graphRules.map (·.id) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered_standard : ruleId ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    ruleId ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      MultiRoot.eval db ((Postings.cartesianSeek.toPass ruleId).run m) = MultiRoot.eval db m) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered_standard, fun m db => (Postings.cartesianSeek.toPass ruleId).preserves db m, ?_⟩
  intro strategy db backend r hd
  exact ⟨r.typed, r.execute_correct db backend, r.execute_typed hd backend⟩

private def expectedRows : Table :=
  [[1, 1, 10], [1, 1, 11], [1, 1, 12], [4, 4, 20], [4, 4, 20], [7, 7, 70]]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem regression :
    (Postings.cartesianSeek.toPass ruleId).run input ≠ input ∧
    MultiRoot.validate sources ((Postings.cartesianSeek.toPass ruleId).run input) =
      MultiRoot.validate sources input ∧
    MultiRoot.eval data ((Postings.cartesianSeek.toPass ruleId).run input) =
      MultiRoot.eval data input ∧
    (input.eval data).head? = some expectedRows := by
  refine ⟨by decide, by decide, by decide, by decide⟩

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  return r.execute data == input.eval data &&
    r.plan.validate sources == input.validate sources &&
    (if enabled then true else r.plan == input)

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

def evidence : Evidence :=
  ⟨ruleId, ``Postings.cartesianSeek, ``sound, ``Optimizer.optimize, ``regression,
   "Cartesian branch fed into index seek over equal ids; repeated ids, parallel edges, NULLs"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.GraphCartesianIndexSeek
