import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.SortOrderedAppend
open DAG Verification

private def children : Node :=
  .union true 0 1

private def plan (offset fetch : Nat := 0) : List Node :=
  [.sort [{col := 0}] offset none 0, .union true 0 1,
   .values [.number] [[1], [4]], .values [.number] [[3], [5]]]

private def orderedPlan : List Node :=
  [.union true 0 1, .values [.number] [[1], [4]], .values [.number] [[3], [5]]]

private def sources : Schemas := fun _ => some [.number]

private def data : DB := fun _ => []

private def input (offset fetch : Nat) : MultiRoot :=
  ⟨[.sort [{col := 0}] offset none 0, .union true 0 1,
    .values [.number] [[1], [4]], .values [.number] [[3], [5]]], [0, 3, 0]⟩

private def expected (offset : Nat) : List Node :=
  if offset = 0 then orderedPlan
  else [.sort [] offset none 0, .union true 0 1,
    .values [.number] [[1], [4]], .values [.number] [[3], [5]]]

private def rules := sortRules.filter (·.id == "sort.elim")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100 }, registry := (Registry.create rules).get (by decide) }

private def request (offset : Nat) (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input offset, sources, strategy, disabled := if enabled then [] else ["sort.elim"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem registered : "sort.elim" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "sort.elim" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (k : List SortKey) (o f : Option Nat) (i : NodeId) (db : DB),
      (sortElimRule.apply db 0 (.sort k o f i)).exec db = (.sort k o f i).exec db) ∧
    ∀ (q : OptimizationRequest) (r : OptimizationResult opt q) (db : DB) (backend : Execution),
      db.Conforms q.sources →
      r.plan.validate q.sources = q.plan.validate q.sources ∧
      r.execute db backend = q.plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, ?_, ?_⟩
  · intro k o f i db
    cases h : sortElimRule.apply db 0 (.sort k o f i) with
    | byLeaf => rfl
    | keep n => rfl
    | to n => rfl
  · intro q r db backend hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

private def shapeCases : List (Nat × List Node) :=
  [(0, expected 0), (2, expected 2), (5, expected 5)]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem regression :
    shapeCases.all (fun (o, e) =>
      (MultiRoot.step (sortElimRule.apply data 0) (input o)).nodes == e) = true ∧
    ((MultiRoot.step (sortElimRule.apply data 0) (input 0)).nodes.validate sources ==
      some [[.number], [.number], [.number], [.number], [.number]]) := by decide

private def check (strategy : Strategy) (enabled : Bool) (offset : Nat) : Bool := Id.run do
  let some r := opt.optimize (request offset strategy enabled) | return false
  let planExp := if enabled then expected offset else plan offset false
  return r.plan.nodes == (if enabled then expected offset else
      [.sort [{col := 0}] offset none 0, .union true 0 1,
       .values [.number] [[1], [4]], .values [.number] [[3], [5]]]) &&
    r.plan.validate sources == some [[.number], [.number], [.number], [.number], [.number]] &&
    r.execute data .pure ==
      (if offset = 0 then [[[1], [4], [3], [5]], [[1], [4], [3], [5]], [[1], [4]], [[1], [4]], [[3], [5]]]
       else [[[1], [3], [4], [5]], [[1], [3], [4], [5]], [[1], [4]], [[1], [4]], [[3], [5]]])

#guard shapeCases.all fun (o, _) => check .exact true o
#guard shapeCases.all fun (o, _) => check (.bounded 1) true o
#guard shapeCases.all fun (o, _) => check (.hep 1) true o
#guard shapeCases.all fun (o, _) => check .exact false o
#guard Id.run do
  let some r := opt.optimize (request 0 .exact true) | return false
  return r.plan.nodes == orderedPlan && r.cost <= opt.objective (input 0)

def evidence : Evidence :=
  ⟨"sort.ordered-append", ``sortElimRule, ``sound, ``Optimizer.optimize, ``regression,
   "Eliminate sorting over an ordered concatenation of already-ordered VALUES inputs; disabled control and offsets"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.SortOrderedAppend
