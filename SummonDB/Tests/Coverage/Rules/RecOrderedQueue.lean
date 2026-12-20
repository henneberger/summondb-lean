import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.RecOrderedQueue
open DAG Verification Rules.Graph

private def rules := graphRules.filter (·.id == "rec.ordered-queue")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def pass := Frontier.orderedQueue.toPass "rec.ordered-queue"

private def sources : Schemas
  | "edges" => some [.number, .number]
  | _ => none

private def data : DB
  | "edges" => [[1, 2], [1, 3], [2, 4], [3, 4], [4, 1]]
  | _ => []

private def walk (limit : Nat) : Iteration :=
  { condition := .eq (.col 0) (.col 2), project := Frontier.depthStep, limit }

private def seed : Node := .values [.number, .number] [[1, 0]]

private def input (cap : Nat) : MultiRoot :=
  ⟨[.sort [] 0 (some cap) 0, .repeatUnion (walk 5) 0 1, seed, .scan "edges"], [0, 0, 2]⟩

-- Pruning leaves an empty slot for the original iteration. Both prefix
-- consumers share the bounded copy and the seed remains independently visible.
private def expected (cap : Nat) : MultiRoot :=
  ⟨[.sort [] 0 (some cap) 0, .repeatUnion (walk cap) 1 2, .values [] [],
    seed, .scan "edges"], [0, 0, 3]⟩

private def outSchema : List Schema := List.replicate 3 [.number, .number]

private def expectedRows (cap : Nat) : Table :=
  [[1, 0], [2, 1], [3, 1], [4, 2], [1, 3]].take cap

private def request (cap : Nat) (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input cap, sources, strategy,
    disabled := if enabled then [] else ["rec.ordered-queue"] }

theorem registered : "rec.ordered-queue" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "rec.ordered-queue" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (pass.run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request 2 strategy true)),
      db.Conforms (request 2 strategy true).sources →
      r.plan.validate (request 2 strategy true).sources =
        (input 2).validate (request 2 strategy true).sources ∧
      r.execute db backend = (input 2).eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => pass.preserves db m, ?_⟩
  intro strategy db backend r hd
  exact ⟨r.typed, r.execute_correct db backend, r.execute_typed hd backend⟩

private def check (cap : Nat) (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request cap strategy enabled) | return false
  let target := if enabled then expected cap else input cap
  let rows := expectedRows cap
  return r.plan == target && r.execute data == [rows, rows, [[1, 0]]] &&
    r.plan.validate sources == some outSchema

theorem regression : (pass.run (input 2)).trim.prune = expected 2 ∧
    (expected 2).validate sources = some outSchema ∧
    pass.run (input 5) = input 5 := by decide

#guard check 1 .exact true
#guard check 2 (.bounded 1) true
#guard check 3 (.hep 1) true
#guard check 4 .exact true
#guard check 2 .exact false
#guard check 1 .exact false

def evidence : Evidence :=
  ⟨"rec.ordered-queue", ``Frontier.orderedQueue, ``sound, ``Optimizer.optimize, ``regression,
   "Bound FIFO recursive iteration under LIMIT while preserving breadth-first output"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.RecOrderedQueue
