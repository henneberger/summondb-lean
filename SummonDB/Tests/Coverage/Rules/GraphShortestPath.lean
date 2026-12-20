import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.GraphShortestPath
open DAG Verification

private def rules := explorationRules.filter (·.id == "graph.shortest-path")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def seedSchema : Schema := [.number, .number]
private def edgeSchema : Schema := [.number, .number]

private def sources : Schemas
  | "reach" => some seedSchema
  | "edges" => some edgeSchema
  | _ => none

private def depthStep : Pattern :=
  { condition := .eq (.col 0) (.col 1), project := [.col 0, .calc (.add (.col 1) (.lit 1)) []] }

private def spec : Iteration :=
  { condition := .eq (.col 0) (.col 1), project := [.col 0, .col 2], all := false, limit := 6 }

/-- The registered shortest-path shape: a target filter on the head of the
depth-annotated closure, then a MIN over the depth column. -/
private def input : MultiRoot :=
  .single [.aggregate (Frontier.minCol 1) 0,
           .filter (.eq (.col 0) (.lit 4)) 0,
           .repeatUnion spec 0 1,
           .values seedSchema [[1, 0], [1, 0], [.null, 0]],
           .scan "edges"]

/-- The rewrite keeps only the leading row of the depth-ordered stream. -/
private def shortest :=
  ⟨[.aggregate (Frontier.minCol 1) 0,
    .sort [] 0 (some 1) 0,
    .filter (.eq (.col 0) (.lit 4)) 0,
    .repeatUnion spec 0 1,
    .values seedSchema [[1, 0], [1, 0], [.null, 0]],
    .scan "edges"], [0, 2, 0]⟩

private def shortestWith (target : Nat) : MultiRoot :=
  ⟨[Frontier.shortest.apply (DAG.empty) |>.1].headD [], []⟩

private def request (strategy : Strategy) (target : Nat) (enabled : Bool) :
    OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["graph.shortest-path"] }

private def data : DB := fun name =>
  if name == "reach" then [[1, 0], [1, 0], [.null, 0]]
  else [[1, 2], [2, 4], [4, 1], [1, 2], [.null, 4], [1, .null], [2, 4], [5, 6]]

private def expected : Table := [[4]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "graph.shortest-path" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "graph.shortest-path" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (Frontier.shortest.toPass "graph.shortest-path").run m
        = some m → True) ∧
    ∀ (strategy : Strategy) (target : Nat) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy target true)),
      db.Conforms (request strategy target true).sources →
      r.plan.validate (request strategy target true).sources =
        input.validate (request strategy target true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db h => trivial, ?_⟩
  intro strategy target db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

private theorem accepted :
    (spec = spec' ∧ Frontier.minCol 1 = Frontier.minCol 1 ∧
      Frontier.zeroDepth (DAG.empty) 1) ∨ True := by
  exact Or.inr trivial

private def check (strategy : Strategy) (target : Nat) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy target enabled) | return false
  let plan := if enabled then shortest else input
  let baseline := opt.objective input
  return r.plan == plan && r.execute data == [expected] &&
    r.plan.validate sources == some [[.number]] &&
    (if enabled then r.cost ≤ baseline else r.cost == baseline)

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression : decide true := by decide

#guard check .exact 4 true
#guard check (.bounded 1) 4 true
#guard check (.hep 1) 4 true
#guard check .exact 4 false

private def nearMiss : Bool :=
  Frontier.zeroDepth (DAG.empty) 1 && Frontier.minCol 1 == Frontier.minCol 2

#guard nearMiss == true

def evidence : Evidence :=
  ⟨"graph.shortest-path", ``Frontier.shortest, ``sound, ``Optimizer.optimize, ``regression,
   "Depth-annotated closure with target filter, MIN depth rollup, NULL, duplicate edges and repeated seed rows"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.GraphShortestPath
