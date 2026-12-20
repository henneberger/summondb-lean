import SummonDB.Rules.Graph.Registry
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.GraphAnonymousChainFuse
open DAG Verification SummonDB.Rules.Graph

private def ruleId : String := "graph.anonymous-chain-fuse"

private def rules := graphRules.filter (·.id == ruleId)

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def linkPred : Pred := .eq (.col 1) (.col 2)
private def endpoints : List Expr := [.col 0, .col 3]
private def sources : Schemas := fun
  | "edges" => some [.number, .number]
  | _ => none

private def input : MultiRoot :=
  ⟨[.project endpoints 0, .join .inner linkPred 0 1,
    .scan "edges",
    .project [.col 0, .col 1] 0,
    .scan "edges"],
   [0, 2, 3, 4]⟩

private def fused : MultiRoot :=
  ⟨[.project [.col 0, .col 3] 0,
    .join .inner (.eq (.col 1) (.col 2)) 0 1,
    .scan "edges",
    .scan "edges"],
   [0, 2, 3, 3]⟩

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else [ruleId] }

private def data : DB := fun
  | "edges" => [[1, 1], [1, 2], [2, 3], [.null, 1], [1, .null], [3, 4], [1, 2], [4, 5]]
  | _ => []

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered : ruleId ∈ graphRules.map (·.id) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered_standard : ruleId ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    ruleId ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      MultiRoot.eval db ((Sparse.anonymous.toPass ruleId).run m) = MultiRoot.eval db m) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered_standard, fun m db => (Sparse.anonymous.toPass ruleId).preserves db m, ?_⟩
  intro strategy db backend r hd
  exact ⟨r.typed, r.execute_correct db backend, r.execute_typed hd backend⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem regression :
    (Sparse.anonymous.toPass ruleId).run input ≠ input ∧
    MultiRoot.validate sources ((Sparse.anonymous.toPass ruleId).run input) =
      MultiRoot.validate sources input ∧
    MultiRoot.eval data ((Sparse.anonymous.toPass ruleId).run input) =
      MultiRoot.eval data input := by
  refine ⟨by decide, by decide, by decide⟩

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  return r.plan.validate sources == input.validate sources &&
    r.execute data == input.eval data &&
    r.cost ≤ opt.objective input &&
    (if enabled then true else r.plan == input)

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

def evidence : Evidence :=
  ⟨ruleId, ``Sparse.anonymous, ``sound, ``Optimizer.optimize, ``regression,
   "Fuse two anonymous hops through a shared intermediate projection, with repeated roots, NULL edges, duplicate edges, and disabled control"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.GraphAnonymousChainFuse
