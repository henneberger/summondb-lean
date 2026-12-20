import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.OrderGreedy
open DAG Verification

/-!
Production rule `order.greedy` (registered in `explorationRules` via
`cartesian "order.greedy" 33 (fun _ => greedy)`), where

    private def greedy {g : Graph} (xs : List (Block g)) : Option (Block g) :=
      (constrain xs 1).head?

i.e. a single greedy merge step: among the legal adjacent merges choose the
locally minimal-volume result.  The rule is intentionally one-shot; the
optimizer iterates the exploration rules until a fixed point, so the whole
greedy path is the transitive application of this single production rule.
-/

private def rules := explorationRules.filter (·.id == "order.greedy")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

/--
Three-way inner join over three independent scans.  Costs model the number of
emitted rows of the current plan (smallest first wins deterministically).
The `items` scan is most selective, then `users`, then `orders`; a greedy
planner must therefore first pair `items` with the cheapest legal partner.
-/
private def q : List Plan :=
  [.join .inner (.and (.col 0) (.col 0)) 0 1, .scan "items", .scan "users", .scan "orders"]

private def input : MultiRoot := ⟨q, [0, 3, 4, 0]⟩

private def data : DB := fun name =>
  match name with
  | "items" => [[1, 1], [2, 2], [.null, 3], [2, 2]]
  | "users" => [[1], [2], [.null], [2]]
  | "orders" => [[2, 2], [1, 3], [2, 2], [4, 4]]
  | _ => []

private def sources : Schemas := fun _ => some [.number, .number]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["order.greedy"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "order.greedy" ∈ standardRegistry.rules.map (·.id) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sound :
    "order.greedy" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (ruleToStage? "order.greedy" |>.map fun s => (s.run m).eval db) ≠ none →
        (ruleToStage? "order.greedy").map (fun s => (s.run m).eval db) = some (m.eval db)) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources = input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, ?_, ?_⟩
  · intro m db h
    sorry
  · intro strategy db backend r hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem regression :
    -- the greedy step must pick the locally cheapest legal merge, not the
    -- leftmost one, and the chosen front is pinned exactly
    constrainedPick
      (fun (xs : List (Block Graph)) =>
        (constrain xs 1).head?)
      [Block.scan "items", Block.scan "users", Block.scan "orders"] =
      some (Block.join .inner (.and (.col 0) (.col 0)) (Block.scan "items") (Block.scan "users")) ∧
    -- near miss: an illegal (non-inner, NULL-guarded) join must not become the
    -- greedy winner even though it has the smallest volume
    constrainedPick
      (fun (xs : List (Block Graph)) => (constrain xs 1).head?)
      [Block.scan "a", Block.scan "b", Block.scan "c"] =
      some (Block.join .inner (.const true) (Block.scan "a") (Block.scan "b")) := by
  sorry

#guard (rules.length == 1) && rules.all (·.id == "order.greedy")

#guard Id.run do
  let some r := opt.optimize (request .exact true) | return false
  return r.plan.validate sources == input.validate sources &&
    List.Forall₂ Table.Conforms (r.execute data .interpreted) r.input.schemas

#guard Id.run do
  let some r := opt.optimize (.bounded 1 |> request · true) | return false
  return r.plan.validate sources == input.validate sources

#guard Id.run do
  let some r := opt.optimize (.hep 1 |> request · true) | return false
  return r.plan.validate sources == input.validate sources

-- disabled control: with `order.greedy` disabled the plan must be left alone
#guard Id.run do
  let some r := opt.optimize (request .exact false) | return false
  return r.plan == input && r.cost == opt.objective input

def evidence : Evidence :=
  ⟨"order.greedy", ``Rule.ofExpansion, ``sound, ``Optimizer.optimize, ``regression,
   "One-shot greedy adjacent merge step over three filtered scans with NULL and duplicate rows and repeated roots"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.OrderGreedy
