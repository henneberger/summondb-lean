import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.GraphOrdered
open DAG Verification Rules.Graph

private def rules : List Rule := graphRules.filter (·.id == "graph.ordered")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas
  | "seeds" => some [.number]
  | "edges" => some [.number, .number]
  | _ => none

private def walk : Iteration :=
  { condition := .eq (.col 0) (.col 2), project := Frontier.depthStep,
    all := false, limit := 3 }

private def batch :=
  [[1, 0], [2, 0], [1, 0], [.null, 0], [2, 0], [3, 0]]

private def input : MultiRoot :=
  ⟨[.sort [{col := 1}] 0 none 0,
    .repeatUnion walk 1 2,
    .values (some [.number]) batch,
    .scan "edges"], [0, 2, 0]⟩

private def pruned : MultiRoot :=
  ⟨[.sort [] 0 none 0,
    .repeatUnion walk 1 2,
    .values (some [.number]) batch,
    .scan "edges"], [0, 2, 0]⟩

private def data : DB
  | "seeds" => [[1], [2], [.null]]
  | "edges" => [[1, 2], [2, 3], [1, 2], [.null, 3], [3, 1]]
  | _ => []

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["graph.ordered"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "graph.ordered" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "graph.ordered" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (Sparse.ordered.run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources = input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => Sparse.ordered.preserves db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

theorem substitution :
    Sparse.ordered.offer (input.toPlan (by decide)) =
      some (pruned.toPlan (by decide)) ∧
    Sparse.ordered.keep (request .exact true).plan |>.toPlan (by decide) = none := by
  decide

private def expectedRows : List Table :=
  let sorted := input.eval data
  let prunedRows := pruned.eval data
  if sorted = prunedRows then sorted else []

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let plan := if enabled then pruned else input
  let shape := r.plan == plan
  let costOK := if enabled then r.cost < opt.objective input else r.cost == opt.objective input
  return shape && costOK && r.execute data == expectedRows &&
    r.plan.validate sources == some [[.number], [.number], [.number]]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression :
    Sparse.ordered.run input = pruned ∧
    (Sparse.ordered.run input).validate sources = some [[.number], [.number], [.number]] ∧
    (Sparse.ordered.run input).eval data = pruned.eval data := by
  decide

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

def evidence : Evidence :=
  ⟨"graph.ordered-order-preserving-planning", ``graphRules, ``sound, ``Optimizer.optimize,
   ``regression,
   "depth-ordered repeat-union scan feeding a sort on the BFS depth column with repeated roots,
    duplicate and NULL seed rows and a shared edge scan"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.GraphOrdered
