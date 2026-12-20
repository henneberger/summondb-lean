import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.RecOrderedQueue
open DAG Verification

private def rules := explorationRules.filter (·.id == "rec.ordered-queue")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number, .number]

private def data : DB := fun name =>
  if name == "nodes" then [[1, 0], [2, 3], [3, 1], [4, 7]]
  else [[1, 2, 1], [2, 3, 2], [1, 3, 5], [3, 4, 1], [2, 4, 4], [4, 1, 8]]

private def seed : Node := .values [.number, .number] [[1, 0]]

private def hop : Node :=
  .calc (.col 1) [.col 1, .add (.col 1) (.col 5), .col 4] 3

private def recSpec (cap : Nat) (all : Bool) : RecSpec :=
  ⟨.lt (.col 3) (.lit 3), [.col 3, .col 5], all, cap⟩

private def input (cap : Nat) (all : Bool) : MultiRoot :=
  ⟨[.sort [] 0 (some cap) 0, .repeatUnion (recSpec cap all) 0 1, seed,
    .scan "nodes", .scan "edges"], [0, 0, 1, 3, 0]⟩

private def orderedSpec (cap : Nat) : RecSpec :=
  { recSpec cap false with limit := cap }

private def expected (cap : Nat) : MultiRoot :=
  ⟨[.sort [] 0 (some cap) 0, .repeatUnion (orderedSpec cap) 0 1, seed,
    .scan "nodes", .scan "edges"], [0, 0, 1, 3, 0]⟩

private def expectedRows (cap : Nat) : Table :=
  match cap with
  | 1 => [[1, 0]]
  | 2 => [[1, 0], [2, 3]]
  | _ => [[1, 0], [2, 3], [3, 1]]

private def request (cap : Nat) (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input cap false, sources, strategy,
    disabled := if enabled then [] else ["rec.ordered-queue"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "rec.ordered-queue" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "rec.ordered-queue" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (Frontier.orderedQueue.run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request 2 strategy true)),
      db.Conforms (request 2 strategy true).sources →
      r.plan.validate (request 2 strategy true).sources = input 2 false |>.validate (request 2 strategy true).sources ∧
      r.execute db backend = (input 2 false).eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => Frontier.orderedQueue.sound db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

private def check (cap : Nat) (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request cap strategy enabled) | return false
  let shape := if enabled then r.plan == expected cap else r.plan == input cap false
  let rows := if enabled then r.execute data == [expectedRows cap] else true
  let schemaOK := r.plan.validate (request cap strategy enabled).sources ==
    some [[.number, .number], [.number, .number], [.number, .number],
      [.number, .number], [.number, .number, .number]]
  return shape && rows && schemaOK

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression : MultiRoot.step Frontier.orderedQueue (input 2 false) = expected 2 ∧
    (expected 2).validate sources = some [[.number, .number], [.number, .number],
      [.number, .number], [.number, .number], [.number, .number, .number]] := by decide

#guard check 1 .exact true
#guard check 2 .bounded 1 true
#guard check 3 .hep 1 true
#guard check 2 .exact false
#guard !check 1 .exact false

def evidence : Evidence :=
  ⟨"rec.ordered-queue", ``Frontier.orderedQueue, ``sound, ``Optimizer.optimize, ``regression,
   "Priority-ordered recursive CTE queue draining smallest frontier first under bounded LIMIT"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.RecOrderedQueue
