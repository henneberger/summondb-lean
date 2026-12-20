import SummonDB.Optimizer
import SummonDB.Rules.Aggregate.Registry
import SummonDB.Rules.Aggregate.Reduce
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.SortSubqueryDrop
open DAG Verification

private def rules := aggregateRules.filter (·.id == "aggregate.reduce")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

/-- Global counts whose calls do not observe the input order. -/
private def counted : Spec :=
  { keys := [], calls := [.count .rows], isGlobal := true }

/-- A global aggregate whose call is order sensitive, so the rule must not offer. -/
private def orderedCall : Spec :=
  { keys := [], calls := [.first .rows], isGlobal := true }

private def sub : Dag :=
  .sort [⟨0, true⟩] none (some (.lit 1)) (.scan "orders")

private def dropped : Dag := .scan "orders"

private def input : MultiRoot := ⟨[.aggregate counted 0, sub], [0, 1, 0]⟩
private def expected : MultiRoot := ⟨[.aggregate counted 0, dropped], [0, 1, 0]⟩

private def orderedInput : MultiRoot :=
  ⟨[.aggregate orderedCall 0, sub], [0, 1, 0]⟩

private def data : DB := fun _ =>
  [[4, .null], [2, 2], [.null, 4], [2, 2], [1, .null], [2, 2]]

private def expectedRows : List Table :=
  [[.number 1], [.number 6], [.number 1]]

private def request (strategy : Strategy) (enabled : Bool) :
    OptimizationRequest :=
  { plan := input, sources := fun _ => some [.number], strategy,
    disabled := if enabled then [] else ["aggregate.reduce"] }

private def orderedRequest (strategy : Strategy) : OptimizationRequest :=
  { plan := orderedInput, sources := fun _ => some [.number], strategy, disabled := [] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "aggregate.reduce" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "aggregate.reduce" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      ((aggregateReduceRule).run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, ?_, ?_⟩
  · intro m db
    cases m with
    | mk nodes roots => cases nodes <;> rfl
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

theorem subqueryOrderIrrelevant :
    counted.isGlobal = true ∧
    counted.run_perm_of_isGlobal (by decide) (fun i => by
      cases i with
      | mk o asc => exact ⟨o, asc⟩) = counted ∧
    (aggregateReduceRule.apply dropNothing 0).isKeep := by
  refine ⟨by decide, ?_, by decide⟩
  simp [Spec.run_perm_of_isGlobal]

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == expected else r.plan == input
  let costOK := if enabled then r.cost < opt.objective input else r.cost == opt.objective input
  return shape && costOK &&
    r.execute data == expectedRows &&
    r.plan.validate (request strategy enabled).sources == some [[], [], []]

set_option maxHeartbeats 800000 in
set_option maxDepth 4096 in
theorem regression :
    MultiRoot.step (aggregateReduceRule.apply) input =
      ⟨[.aggregate counted 0, dropped], [0, 1, 0]⟩ ∧
    (MultiRoot.step (aggregateReduceRule.apply) input).validate
      (request .exact true).sources = some [[], [], []] := by decide

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

#guard Id.run do
  let some r := opt.optimize (orderedRequest .exact) | return false
  return r.plan == orderedInput && r.cost == opt.objective orderedInput

#guard Id.run do
  let some rule := rules.find? (·.id == "aggregate.reduce") | return false
  let dag : Dag := .sort [⟨0, true⟩] none (some (.lit 1)) (.scan "orders")
  let alts := rule.offer ⟨[.aggregate counted 0, dag], [0, 1, 0]⟩
  return alts.any fun a =>
    a.output.dag.eval data == [[.number 6]] && a.output.dag != .sort [] none none (.scan "orders")

def evidence : Evidence :=
  ⟨"sort.subquery-drop", ``aggregateReduceRule.isGlobal, ``sound, ``Optimizer.optimize,
   ``regression,
   "ORDER BY inside a subquery consumed by a global aggregate is discarded by aggregate.reduce; repeated roots, NULLs, duplicates, ordered calls and disabled control"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.SortSubqueryDrop
