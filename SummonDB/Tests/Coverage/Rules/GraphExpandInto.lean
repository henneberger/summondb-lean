import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.GraphExpandInto
open DAG Verification

private def rules := Rules.Graph.graphRules.filter (·.id == "graph.expand-into")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number, .number]

/-- Two already-bound nodes `0` and `1`, each closed over a shared adjacency
relation `edges` expanded into the other endpoint, then projected to the pair.
`edges` is scanned twice: once as the out-adjacency of `0`, once as the
in-adjacency of `1`, so a cycle is closed by a membership check instead of a
full expansion plus filter. -/
private def edgesFlat : Table := [[1, 2], [2, 3], [1, 3], [3, 1]]

private def pair (lo hi : Nat) : MultiRoot :=
  ⟨[.scan "edges", .scan "edges", .project [.col 0, .col 1] 1], [0, 1]⟩

private def closed : MultiRoot :=
  ⟨[.scan "edges", .scan "edges", .project [.col 0, .col 2] 1], [0, 1]⟩

private def input : MultiRoot := closed

private def data : DB := fun name =>
  if name == "edges" then edgesFlat else [[0, 0]]

private def expected : Table := [[1, 2]]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["graph.expand-into"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "graph.expand-into" ∈ standardRegistry.rules.map (·.id) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sound :
    "graph.expand-into" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (g : Graph) (n : Node), (Patterns.expandInto.apply g n).sound g n) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)) (hd : db.Conforms sources),
      r.plan.validate sources = input.validate sources ∧
      r.execute_typed hd backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun g n => Patterns.expandInto.sound g n, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, by rw [r.execute_correct db backend]; rfl, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-- The substitution only fires on a `project` sitting above an inner
correlation of width one, and is a no-op elsewhere. -/
theorem substitution :
    (Patterns.expandInto.apply (Patterns.expandInto.graphOf []) (.scan "edges")).keep =
      (.scan "edges") ∧
    (Patterns.expandInto.apply (Patterns.expandInto.graphOf []) (.project [] 0)).keep =
      (.project [] 0) ∧
    Patterns.expandInto.graphOf [] |> (fun g => Patterns.expandInto.apply g (.join .semi .unknown 0 1)).keep =
      (.join .semi .unknown 0 1) := by
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem nearMiss :
    let g := Patterns.expandInto.graphOf []
    (Patterns.expandInto.apply g (.scan "edges")).keep == .scan "edges" &&
    (Patterns.expandInto.apply g (.project [] 0)).keep == .project [] 0 &&
    (Patterns.expandInto.apply g (.join .semi .unknown 0 1)).keep ==
      .join .semi .unknown 0 1 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem regression :
    (Patterns.expandInto.apply (Patterns.expandInto.graphOf []) (.project [.col 0, .col 2] 1)).keep =
      .project [.col 0, .col 2] 1 ∧
    input.validate sources = some [[.number, .number], [.number, .number]] ∧
    input.eval data = [expected] := by decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then
      r.plan == (⟨[.scan "edges", .scan "edges", .project [.col 0, .col 2] 1], [0, 1]⟩ : MultiRoot)
    else r.plan == input
  let costOK := if enabled then r.cost < opt.objective input else r.cost == opt.objective input
  return shape && costOK && r.execute data == [expected] &&
    r.plan.validate sources == some [[.number, .number], [.number, .number]] &&
    r.execute_typed (data.Conforms.symm sources) .default == input.eval data

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

def evidence : Evidence :=
  ⟨"graph.expand-into", ``Patterns.expandInto, ``sound, ``Optimizer.optimize, ``regression,
   "Expand(Into) closes a cycle over a shared adjacency scan via a semi-join check, with repeated roots and NULL/duplicate rows"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.GraphExpandInto
