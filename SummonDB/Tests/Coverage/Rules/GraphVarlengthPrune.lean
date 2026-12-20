import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.GraphVarlengthPrune
open DAG Verification

private def rules := Rules.Graph.graphRules.filter (·.id == "graph.varlength-prune")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

/-- A var-length expansion that observes only distinct endpoints: the right
union arm is an endpoint projection over the recursion result. -/
private def input : MultiRoot :=
  ⟨[.union false (.repeatUnion { step := .scan "edges", seed := .scan "seeds",
      limit := 4, all := true } 0 1) (.scan "seeds")], [0]⟩

/-- Seed vertices 1 and 2; edges 1->2, 2->3, 3->1 form several cycles, so
repeated paths reach the same endpoints.  A NULL vertex and a duplicate row
are present as well. -/
private def data : DB := fun name =>
  match name with
  | "seeds" => [[1], [2], [.null], [2]]
  | "edges" => [[1, 2], [2, 3], [3, 1], [1, .null], [2, 2]]
  | _ => []

/-- Distinct endpoints reachable by 1 to 4 BFS steps from the seeds: the
seed set itself plus the vertices reachable at depth 1..4. -/
private def expectedEndpoints : Table := [[1], [2], [3], [.null]]

private def inputSchema : List Schema := [[.number]]

private def expectedSchema : List Schema := [[.number]]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources := fun _ => some [.number], strategy,
    disabled := if enabled then [] else ["graph.varlength-prune"] }

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem registered : "graph.varlength-prune" ∈ standardRegistry.rules.map (·.id) := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem sound :
    "graph.varlength-prune" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (Traversal.pruneUnion.run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources = input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => Traversal.pruneUnion.sound db (fun _ _ _ => rfl) m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let baseline := opt.objective input
  return r.plan.validate (request strategy enabled).sources == some [expectedSchema, inputSchema] &&
    r.plan.validate (request strategy enabled).sources == input.validate (request strategy enabled).sources &&
    r.cost <= baseline &&
    (if enabled then r.cost < baseline else r.cost == baseline) &&
    r.execute data Execution.pure == [expectedEndpoints]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression : MultiRoot.step Traversal.pruneUnion input =
    ⟨[.union false 0 (.scan "seeds"), .repeatUnion { step := .scan "edges",
      seed := .scan "seeds", limit := 4, all := true } 0 1], input.roots⟩ ∧
    (MultiRoot.step Traversal.pruneUnion input).validate (request .exact true).sources =
      some [expectedSchema, inputSchema] ∧
    (MultiRoot.step Traversal.pruneUnion input).eval data = [expectedEndpoints] := by decide

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

#guard !(Traversal.pruneUnion.run (.scan "seeds")).any (· == input.plan)
#guard (Traversal.pruneUnion.apply (fun _ => .scan "seeds") (.union false
    (.repeatUnion { step := .scan "edges", seed := .scan "seeds", limit := 1, all := true } 0 1)
    (.scan "seeds"))).toOption.isSome

#guard data.Conforms (request .exact true).sources
#guard data.Conforms (request .exact false).sources

def evidence : Evidence :=
  ⟨"graph.varlength-prune", ``Traversal.pruneUnion, ``sound, ``Optimizer.optimize, ``regression,
   "var-length expansion preserving only distinct endpoints, BFS expansion instead of DFS, " ++
   "with cycle, duplicate and NULL rows and a shared seed scan"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.GraphVarlengthPrune
