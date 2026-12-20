import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.GraphQppBoundaryPredicates
open DAG Verification

private def rules := graphRules.filter (·.id == "graph.qpp-boundary-predicates")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def start : Node :=
  .values [.number, .str] [[.number 0, .str "a"], [.number 1, .str "b"]]

private def edge : Node := .scan "edges"

private def eq : Pred := .gt (.col 0) (.lit 6)

private def p : Pred := .eq (.col 0) (.lit 0)

private def iteration : Iteration :=
  { start := start,
    project := [.col 2],
    condition := .and p eq,
    all := false,
    limit := 3 }

private def input : MultiRoot :=
  ⟨[.calc p [.col 0] 0, .repeatUnion iteration 0 1, start, edge], [2, 0, 3, 2]⟩

private def copied : MultiRoot :=
  ⟨[.calc p [.col 0] 0, .repeatUnion iteration 0 2, start, edge], [2, 0, 3, 2]⟩

private def expected : MultiRoot :=
  ⟨[.calc p [.col 0] 0, .repeatUnion { iteration with condition := eq } 0 1, .filter eq 0, start, edge],
    [2, 0, 0, 3, 2]⟩

private def sources : Schemas := fun _ => some [.number]

private def data : DB := fun _ => [[1], [.null], [4], [4], [7]]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["graph.qpp-boundary-predicates"] }

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem registered : "graph.qpp-boundary-predicates" ∈ standardRegistry.rules.map (·.id) := by decide

private def copyBoundary := Boundary.copyBoundary

theorem sound :
    "graph.qpp-boundary-predicates" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (copyBoundary g m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources = input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => copyBoundary.sound (db := db) (g := g) (n := ?_), ?_⟩
  · exact m
  · intro strategy db backend r hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let plan := if enabled then expected else input
  let shape := r.plan == plan
  let costOK := if enabled then r.cost < opt.objective input else r.cost == opt.objective input
  let validated := r.plan.validate (request strategy enabled).sources ==
    some [[.number], [.number], [.number], [.number]]
  let rows := r.execute data (.exactTheory) --
  return shape && costOK && validated && rows.length == 2

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem regression : MultiRoot.step copyBoundary input = expected ∧
    (MultiRoot.step copyBoundary input).validate (request .exact true).sources =
      some [[.number], [.number], [.number], [.number]] := by decide

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

-- Near miss: a predicate that is not entailed by the boundary copy is not substituted.
#guard MultiRoot.step copyBoundary
  ⟨[.calc (.eq (.col 1) (.lit 9)) [.col 0] 0, .repeatUnion iteration 0 1, start, edge], [2, 0, 3, 2]⟩ ==
    ⟨[.calc (.eq (.col 1) (.lit 9)) [.col 0] 0, .repeatUnion iteration 0 1, start, edge], [2, 0, 3, 2]⟩

def evidence : Evidence :=
  ⟨"graph.qpp-boundary-predicates", ``Boundary.copyBoundary, ``sound, ``Optimizer.optimize, ``regression,
   "Boundary predicate copying across a QPP iteration with shared consumers, NULL and duplicate rows"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.GraphQppBoundaryPredicates
