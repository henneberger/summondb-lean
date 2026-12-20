import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.GraphIntoVsAllHeuristic
open DAG Verification

/-- A two-column, keyed edge relation.  `chooseInto` measures the left input
of an inner join and consults the right-hand key analysis. -/
private def edgeSchema : Schema := [.number, .number]
private def nodeSchema : Schema := [.number]

private def sources : Schemas
  | "a" => some nodeSchema
  | "b" => some nodeSchema
  | "edges" => some edgeSchema
  | _ => none

private def data : DB
  | "a" => [[1], [2], [.null]]
  | "b" => [[2], [3]]
  | "edges" => [[1, 2], [1, 3], [.null, 2], [2, 2], [2, 2]]
  | _ => []

private def link : Pred := .eq (.col 1) (.col 2)

private def input : MultiRoot :=
  ⟨[.project [.col 0, .col 1] 0, .join .inner link 0 2, .scan "a", .scan "b", .scan "edges"],
   [0, 0]⟩

private def rewritten : MultiRoot :=
  ⟨[.project [.col 0, .col 1] 0, .join .semi link 0 2, .scan "a", .scan "b", .scan "edges"],
   [0, 0]⟩

private def rules := explorationRules.filter (·.id == "graph.into-vs-all-heuristic")

private def opt : Optimizer :=
  { stats := { rows := fun n => if n == "b" then 1 else 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["graph.into-vs-all-heuristic"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "graph.into-vs-all-heuristic" ∈ standardRegistry.rules.map (·.id) := by
  decide

theorem sound :
    "graph.into-vs-all-heuristic" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      (SummonDB.Rules.Graph.Sparse.chooseInto.run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => SummonDB.Rules.Graph.Sparse.chooseInto.sound db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
/-- The production rewrite selects the semi probe only when the edge relation
certifies at most one match and the right input is estimated smaller. -/
theorem regression :
    MultiRoot.step SummonDB.Rules.Graph.Sparse.chooseInto input = rewritten ∧
    rewritten.validate sources = some [[.number, .number], [.number], [.number], [.number]] := by
  decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let plan := if enabled then rewritten else input
  let costOK := if enabled then r.cost < opt.objective input else r.cost == opt.objective input
  return r.plan == plan && costOK && r.execute data == input.eval data &&
    r.plan.validate sources == some [[.number, .number], [.number], [.number], [.number]]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/-- Non-vacuous concrete rows at the distinct roots and schemas, including a
NULL join key and a duplicated edge, plus an empty shared consumer. -/
private def expectedRows : List (List (List Cell)) :=
  [[[1], [2], [2], [1, 2], [1, 2]],
   [[1], [2], [2], [1, 2], [1, 2]]]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem concreteRows :
    input.eval data = expectedRows ∧
    rewritten.eval data = expectedRows ∧
    (⟨[.project [.col 0, .col 1] 0, .join .semi link 0 2, .values nodeSchema [],
      .scan "b", .scan "edges"], [0, 0]⟩ : MultiRoot).eval data =
      [[], [], []] ∧
    ((⟨[.scan "a", .scan "edges"], [0, 0]⟩ : MultiRoot).eval data) =
      [[[1], [2], [.null]], [[1], [2], [.null]]] := by
  decide

#guard (rules.map (·.id)) == ["graph.into-vs-all-heuristic"]
#guard !(rules.isEmpty)

def evidence : Evidence :=
  ⟨"graph.into-vs-all-heuristic", ``SummonDB.Rules.Graph.Sparse.chooseInto, ``sound,
   ``Optimizer.optimize, ``regression,
   "Expand(Into) cardinality heuristic over keyed edges with NULLs, duplicate rows, empty consumers and repeated roots"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.GraphIntoVsAllHeuristic
