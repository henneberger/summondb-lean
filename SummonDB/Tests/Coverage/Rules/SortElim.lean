import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.SortElim
open DAG Verification

private def sortElim : Pass := sortElimRule.toPass "sort.elim"

private def rules := (sortRules ++ sortCandidateRules).filter (·.id == "sort.elim")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100 }, registry := (Registry.create rules).get (by decide) }

private def key (col : Nat) (descending : Bool) (nullsFirst : Bool) : SortKey :=
  { col := col, descending := descending, nullsFirst := nullsFirst }

private def ascending : SortKey := key 0 false false
private def descending : SortKey := key 0 true false
private def nullsFirst : SortKey := key 0 false true

private def orderedRows : Table := [[1], [2], [.null], [.null]]
private def descendingRows : Table := [[2], [1], [.null], [.null]]
private def nullsFirstRows : Table := [[.null], [.null], [1], [2]]
private def duplicateRows : Table := [[1], [1], [1]]

private def inputOrdered : MultiRoot :=
  ⟨[.sort [ascending] 0 none 0, .sort [ascending] 0 none 0, .scan "items",
    .values [.number] orderedRows], [0, 1, 2, 2, 0]⟩
private def expectedOrdered : MultiRoot :=
  ⟨[.sort [] 0 none 0, .sort [] 0 none 0, .scan "items",
    .values [.number] orderedRows], [2, 2, 2, 2, 2]⟩
private def inputDescending : MultiRoot :=
  ⟨[.sort [descending] 0 none 0, .values [.number] descendingRows], [0]⟩
private def expectedDescending : MultiRoot :=
  ⟨[.sort [] 0 none 0, .values [.number] descendingRows], [0]⟩
private def inputNullsFirst : MultiRoot :=
  ⟨[.sort [nullsFirst] 0 none 0, .values [.number] nullsFirstRows], [0]⟩
private def expectedNullsFirst : MultiRoot :=
  ⟨[.sort [] 0 none 0, .values [.number] nullsFirstRows], [0]⟩
private def inputBounded : MultiRoot :=
  ⟨[.sort [ascending] 1 (some 2) 0, .values [.number] orderedRows], [0]⟩
private def inputEmpty : MultiRoot :=
  ⟨[.sort [ascending] 0 none 0, .values [.number] []], [0]⟩
private def inputDuplicates : MultiRoot :=
  ⟨[.sort [ascending] 0 none 0, .values [.number] duplicateRows], [0]⟩

private def sources : Schemas := fun _ => some [.number]
private def data : DB := fun _ => orderedRows

private def request (m : MultiRoot) (strategy : Strategy) (enabled : Bool) :
    OptimizationRequest :=
  { plan := m, sources := sources, strategy,
    disabled := if enabled then [] else ["sort.elim"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "sort.elim" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "sort.elim" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ m db, (sortElim.run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request inputOrdered strategy true)),
      db.Conforms (request inputOrdered strategy true).sources →
      r.plan.validate (request inputOrdered strategy true).sources =
        inputOrdered.validate (request inputOrdered strategy true).sources ∧
      r.execute db backend = r.input.dag.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => sortElim.preserves db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, ?_, r.execute_typed hd backend⟩
  rw [r.execute_correct db backend]
  have h := r.sound db
  change MultiRoot.eval db r.plan = MultiRoot.eval db inputOrdered at h
  rw [r.original] at h
  exact h

private def schemasOf (m : MultiRoot) : Option (List Schema) :=
  m.validate sources

private def checkOrdered (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request inputOrdered strategy enabled) | return false
  let plan := if enabled then expectedOrdered else inputOrdered
  let baseline := opt.objective inputOrdered
  let expectedRows : List Table := if enabled then
    [[[1]], [[2]], [[.null]], [[.null]], [[1]], [[2]], [[.null]], [[.null]],
     [[1]], [[2]], [[.null]], [[.null]], [[1]], [[2]], [[.null]], [[.null]],
     [[1]], [[2]], [[.null]], [[.null]]]
    else inputOrdered.eval data
  return r.plan == plan && r.execute data == expectedRows &&
    schemasOf r.plan == schemasOf inputOrdered &&
    (if enabled then r.cost < baseline else r.cost == baseline)

private def checkBoundary (strategy : Strategy) : Bool := Id.run do
  let some r := opt.optimize (request inputBounded strategy true) | return false
  return r.plan == inputBounded && r.execute data == [[[2]]]

private def checkEmpty (strategy : Strategy) : Bool := Id.run do
  let some r := opt.optimize (request inputEmpty strategy true) | return false
  return r.plan == inputEmpty && r.execute data == []

private def checkDuplicate (strategy : Strategy) : Bool := Id.run do
  let some r := opt.optimize (request inputDuplicates strategy true) | return false
  return r.plan == inputDuplicates && r.execute data == [[[1], [1], [1]]]

private def checkNearMiss : Bool := Id.run do
  let some r := opt.optimize (request inputDescending .exact true) | return false
  let some r2 := opt.optimize (request inputNullsFirst .exact true) | return false
  return r.plan == inputDescending && r2.plan == inputNullsFirst

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression : MultiRoot.step sortElim inputOrdered = expectedOrdered ∧
    MultiRoot.step sortElim inputDescending = expectedDescending ∧
    MultiRoot.step sortElim inputNullsFirst = expectedNullsFirst ∧
    MultiRoot.step sortElim inputBounded = inputBounded ∧
    MultiRoot.step sortElim inputEmpty = inputEmpty ∧
    MultiRoot.step sortElim inputDuplicates = inputDuplicates ∧
    (MultiRoot.step sortElim inputOrdered).validate sources =
      some [[.number], [.number], [.number], [.number], [.number]] := by
  decide

#guard checkOrdered .exact true
#guard checkOrdered (.bounded 1) true
#guard checkOrdered (.hep 1) true
#guard checkOrdered .exact false
#guard checkBoundary .exact
#guard checkEmpty .exact
#guard checkDuplicate .exact
#guard checkNearMiss

def evidence : Evidence :=
  ⟨"sort.elim", ``sortElimRule, ``sound, ``Optimizer.optimize, ``regression,
   "Eliminate redundant leading sorts only when input value/union/projection order matches ascending, descending, NULL placement, and complete keys; retain bounded, empty, duplicate, and nonmatching plans."⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.SortElim
