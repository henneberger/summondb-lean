import SummonDB.Optimizer
import SummonDB.Rules.Graph.Registry
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.GraphCountStore
open DAG Verification

private def rules := Rules.Graph.graphRules.filter (·.id == "graph.count-store")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100 }, registry := (Registry.create rules).get (by decide) }

private def nodeSchema : Schema := [.number, .scalar .text]
private def edgeSchema : Schema := [.number, .number, .scalar .text]

private def sources : Schemas
  | "nodes" => some nodeSchema
  | "edges" => some edgeSchema
  | _ => none

private def countAll : Grouping := { calls := [{fn := .count, distinct := false}] }

private def peopleCount (factory : (Nat → Cell) → Nat) : MultiRoot :=
  let label : Cell := .text "Person"
  ⟨[.aggregate countAll 0,
    .filter (.eq (.col (factory 1)) (.lit label)) 0,
    .scan "nodes"],
   [0, 0, 0]⟩

private def typedCount (strategy : Strategy) (enabled : Bool) (factory : (Nat → Cell) → Nat) :
    OptimizationRequest :=
  { plan := peopleCount factory,
    sources := sources,
    strategy := strategy,
    disabled := if enabled then [] else ["graph.count-store"] }

private def data : DB
  | "nodes" => [[1, .text "Person"], [2, .text "Person"], [3, .text "Company"],
                [4, .text "Person"], [.null, .text "Person"]]
  | _ => []

private def expected : Table := [[Cell.num (3 : ℚ)]]

private def check (strategy : Strategy) (enabled : Bool) (factory : (Nat → Cell) → Nat) : Bool :=
  Id.run do
    let some r := opt.optimize (typedCount strategy enabled factory) | return false
    let plan := if enabled then
      ⟨[.aggregate countAll 0, .scan "nodes"], [0, 0, 0]⟩
    else peopleCount factory
    let base := opt.objective (peopleCount factory)
    return r.plan == plan && r.execute data == [expected, expected, expected] &&
      r.plan.validate sources == some [[[.number]], [.number], [.number]] &&
      (if enabled then r.cost < base else r.cost == base)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "graph.count-store" ∈ Rules.Graph.graphRules.map (·.id) := by decide

theorem sound :
    "graph.count-store" ∈ Rules.Graph.graphRules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (Postings.countStore.run m).eval db = m.eval db) ∧
    ∀ (q : OptimizationRequest) (r : OptimizationResult opt q) (db : DB) (backend : Execution),
      db.Conforms q.sources →
      r.plan.validate q.sources = q.plan.validate q.sources ∧
      r.execute db backend = q.plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => Postings.countStore.preserves db m, ?_⟩
  intro q r db backend hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend]
  exact r.input.eval_sound hd

private def simpleCount :=
  peopleCount (fun _ => 1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem regression :
    MultiRoot.step Postings.countStore simpleCount =
      ⟨[.aggregate countAll 0, .scan "nodes"], [0, 0, 0]⟩ ∧
    (MultiRoot.step Postings.countStore simpleCount).validate sources =
      some [[.number], [.number], [.number]] := by decide

#guard check .exact true (fun _ => 1)
#guard check (.bounded 1) true (fun _ => 1)
#guard check (.hep 1) true (fun _ => 1)
#guard check .exact false (fun _ => 1)

#guard
  let q := typedCount .exact false (fun n => if n = 1 then 2 else 1)
  Id.run do
    let some r := opt.optimize q | return false
    return r.plan == q.plan && r.execute data == [expected, expected, expected]

#guard
  let q := typedCount .exact false (fun _ => 1)
  Id.run do
    let some r := opt.optimize q | return false
    return r.execute [] == [[[Cell.num (0 : ℚ)]], expected, [[Cell.num (0 : ℚ)]]]

#guard
  let q := typedCount .exact true (fun _ => 1)
  Id.run do
    let some r := opt.optimize q | return false
    return r.plan.validate sources == some [[[.number]], [.number], [.number]]

def evidence : Evidence :=
  ⟨"graph.count-store", ``Postings.countStore, ``sound, ``Optimizer.optimize, ``regression,
   "Count from label store over repeated roots with NULL, duplicates, empty and shared scans"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.GraphCountStore
