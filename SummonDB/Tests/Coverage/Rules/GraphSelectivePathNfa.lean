import SummonDB.Optimizer
import SummonDB.Rules.Graph.Registry
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.GraphSelectivePathNfa
open DAG Verification

private def rules := Rules.Graph.graphRules.filter (·.id == "graph.selective-path-nfa")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def cond : Pred :=
  .and (.and (.eq (.col 0) (.col 2)) (.eq (.col 1) (.col 4))) (.gt (.col 3) (.lit 0))

private def seed : Node := .values [.number, .number, .number, .number] [[1, 2, 0, 1], [2, 1, 2, 0]]

private def edgeTable : Table :=
  [[1, 2], [1, 1], [1, 2], [.null, 2], [4, 1]]

private def edgeSchema : Schema := [.number, .number]

private def initial : MultiRoot := ⟨[.scan "edge", seed], [0, 1]⟩

private def input : MultiRoot :=
  ⟨[.repeatUnion ⟨cond, [.col 3, .col 5], false, 3⟩ 0 1, .scan "edge", seed], [0, 2, 0]⟩

private def rewritten : MultiRoot :=
  ⟨[.repeatUnion ⟨.gt (.col 3) (.lit 0), [.col 3, .col 5], false, 3⟩ 2 0,
     .union false 0 0,
     .filter (.and (.eq (.col 0) (.col 2)) (.eq (.col 1) (.col 4))) 1], [0, 2, 0]⟩

private def sources : Schemas := fun _ =>
  if _ == "edge" then some edgeSchema else some [.number, .number, .number, .number]

private def data : DB := fun name =>
  if name == "edge" then edgeTable else [[1, 2, 0, 1], [2, 1, 2, 0]]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["graph.selective-path-nfa"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered : "graph.selective-path-nfa" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "graph.selective-path-nfa" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (g : Node) (db : DB), (Frontier.selectiveNfa.apply g (.repeatUnion ⟨cond, [.col 3, .col 5], false, 3⟩ 0 1)).eval db =
      (.repeatUnion ⟨cond, [.col 3, .col 5], false, 3⟩ 0 1).eval db) ∧
    (∀ (q : OptimizationRequest) (r : OptimizationResult opt q) (db : DB) (backend : Execution),
      q.strategy = .exact → db.Conforms q.sources → r.execute db backend = q.plan.eval db) := by
  refine ⟨registered, ?_, ?_⟩
  · intro g db
    have h := Frontier.selectiveNfa.sound db g
      (.repeatUnion ⟨cond, [.col 3, .col 5], false, 3⟩ 0 1) (by decide) (by decide)
    simpa using h
  · intro q r db backend hstrat hd
    rw [r.execute_correct db backend, ← r.original]

private def expectedOutput : List Table :=
  [[[1, 2, 0, 1], [1, 1, 0, 1], [2, 1, 2, 0]],
   [[1, 2, 0, 1], [1, 1, 0, 1], [2, 1, 2, 0]]]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem regression :
    MultiRoot.step Frontier.selectiveNfa input = rewritten ∧
    rewritten.roots = [0, 2, 0] ∧
    rewritten.schemas sources = some [[.number, .number, .number, .number],
      [.number, .number, .number, .number],
      [.number, .number, .number, .number]] := by
  decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == rewritten else r.plan == input
  let costOK := if enabled then r.cost < opt.objective input else r.cost == opt.objective input
  return shape && costOK &&
    r.plan.validate sources == some [[.number, .number, .number, .number],
      [.number, .number, .number, .number],
      [.number, .number, .number, .number]] &&
    r.plan.eval data == expectedOutput

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

#guard Id.run do
  let some r := opt.optimize (request .exact true) | return false
  return r.execute data (.exact) == expectedOutput

def evidence : Evidence :=
  ⟨"graph.selective-path-nfa", ``Frontier.selectiveNfa, ``sound, ``Optimizer.optimize, ``regression,
   "Selective path pattern with conjunctive edge predicate, repeated roots and duplicated shared edge scan"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.GraphSelectivePathNfa
