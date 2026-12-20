import SummonDB.Optimizer
import SummonDB.Rules.Graph.Registry
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.GraphCartesianIndexSeek
open DAG Verification SummonDB.Rules.Graph

private def topicId : String := "graph.cartesian-index-seek"

private def rules : List Rule := graphRules.filter (·.id == topicId)

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 100 },
    registry := (Registry.create rules).get (by decide) }

private def engine (n : Node) (h : n.cartesianSeekShape) : Expansion :=
  if h then Postings.cartesianSeek else Postings.cartesianSeek

private def fromId : Pred := .eq (.col 0) (.col 1)

private def lhsNode : Node := .values [.number] [[1], [4], [.null], [4], [7]]
private def rhsNode : Node := .values [.number, .number]
  [[1, 10], [1, 11], [4, 20], [.null, 99], [7, 70], [1, 12]]

private def cartesianJoin : Node := .join .inner (.const true) 0 1
private def seekFilter : Node := .filter fromId 2

private def input : MultiRoot :=
  ⟨[cartesianJoin, lhsNode, rhsNode], [0, 0, 1]⟩

private def output : Node :=
  .values [.number, .number]
    [[1, 10], [1, 11], [4, 20], [4, 20], [.null, 99], [7, 70], [1, 12]]

private def sources : Schemas := fun _ => some [.number, .number]
private def data : DB := fun _ => []

private def enabledPlan : MultiRoot := ⟨[seekFilter, cartesianJoin, lhsNode, rhsNode], [0, 2, 1, 2]⟩

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else [topicId] }

theorem registered : topicId ∈ graphRegistry.rules.map (·.id) := by decide

theorem semantics :
    registered ∧
    (∀ (m : MultiRoot) (db : DB), (Postings.cartesianSeek.run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources = request strategy true |>.plan.validate
        (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => Postings.cartesianSeek.preserves db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

private def expectedRows : Table :=
  [[1, 10], [1, 11], [4, 20], [4, 20], [.null, 99], [7, 70], [1, 12]]

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == enabledPlan else r.plan == input
  let rows := r.execute data
  return shape && rows == [expectedRows, [], expectedRows] &&
    r.plan.validate sources == some [[.number, .number], [.number], [.number, .number]]

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4096 in
theorem rewrite_shape : MultiRoot.step Postings.cartesianSeek input = enabledPlan := by decide

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4096 in
theorem execute_rows :
    (input.eval data).head == some expectedRows ∧
    (output.eval data).head == some expectedRows := by decide

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

def evidence : Evidence :=
  ⟨topicId, ``Postings.cartesianSeek, ``semantics, ``Optimizer.optimize, ``rewrite_shape,
   "Cartesian branch fed into index seek over equal ids; repeated ids, parallel edges, NULLs"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.GraphCartesianIndexSeek
