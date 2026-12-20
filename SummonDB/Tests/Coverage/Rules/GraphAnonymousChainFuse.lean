import SummonDB.Optimizer
import SummonDB.Rules.Graph.Registry
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.GraphAnonymousChainFuse
open DAG Verification

private def rules := Rules.Graph.graphRules.filter (·.id == "graph.anonymous-chain-fuse")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def linkPred : Pred := .eq (.col 1) (.col 2)
private def endpoints : List Expr := [.col 0, .col 3]
private def sources : Schemas := fun
  | "edges" => some [.number, .number]
  | "short" => some [.number, .number]
  | _ => none

/-- Shared source scan, shared two-hop endpoint projection, and a two-hop
join over two anonymous edges. The shared references make the test exercise
the real multi-root optimizer while keeping every reference absolute. -/
private def input : MultiRoot :=
  ⟨[.project endpoints 0, .join .inner linkPred 0 1,
    .project [.col 0, .col 3] 0, .join .inner linkPred 0 1,
    .project [.col 0, .col 3] 1, .scan "edges"],
   [0, 2, 4, 0]⟩

private def fused : MultiRoot :=
  ⟨[.project [.col 0, .col 2] 0,
    .join .inner (.eq (.col 1) (.col 2)) 0 1,
    .join .inner linkPred 0 1,
    .project [.col 0, .col 3] 1, .scan "edges"],
   [0, 1, 2, 4, 0]⟩

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["graph.anonymous-chain-fuse"] }

private def data : DB := fun
  | "edges" => [[1, 1], [1, 2], [2, 3], [.null, 1], [1, .null], [3, 4], [1, 2], [4, 5]]
  | _ => []

private def expected : List Table :=
  [[[1, 2], [1, 2]], [[1, 2], [1, 2]], [[1, 2], [1, 2]], [[1, 2], [1, 2]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered : "graph.anonymous-chain-fuse" ∈
    Rules.Graph.graphRules.map (·.id) := by decide

theorem sound :
    "graph.anonymous-chain-fuse" ∈ Rules.Graph.graphRules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      (Sparse.anonymous.run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources = input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, ?_, ?_⟩
  · intro m db
    exact Sparse.anonymous.sound db (fun _ => []) m
  · intro strategy db backend r hd
    refine ⟨?_, ?_, ?_⟩
    · rw [r.typed]
    · rw [r.execute_correct db backend, ← r.original]
    · rw [r.execute_correct db backend, ← r.original]
      exact r.input.eval_sound hd

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
/-- The independent regression pins the exact replacement graph, its
validated output schema, and the concrete rows at every repeated root.
The left operand has width two, so `Sparse.anonymous` applies exactly. -/
theorem regression :
    let out := MultiRoot.step (Sparse.anonymous.withPass "graph.anonymous-chain-fuse") input
    out.plan == fused ∧
    out.plan.validate sources == input.validate sources ∧
    out.plan.eval data == input.eval data ∧
    out.plan.eval data == expected := by
  decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let baseline := opt.objective input
  let plan := if enabled then fused else input
  return r.plan == plan &&
    r.plan.validate sources == input.validate sources &&
    r.execute data == expected &&
    r.execute data == input.eval data &&
    (if enabled then r.cost < baseline else r.cost == baseline)

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

#guard Id.run do
  let some r := opt.optimize (request .exact false) | return false
  return r.plan == input && r.execute data == expected

def evidence : Evidence :=
  ⟨"graph.anonymous-chain-fuse", ``Sparse.anonymous, ``sound, ``Optimizer.optimize, ``regression,
   "Fuse two anonymous hops through a shared unlabeled intermediate projection, with repeated roots, NULL edges, duplicate edges, empty edge inputs, and disabled control"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.GraphAnonymousChainFuse