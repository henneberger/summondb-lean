import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.PredJoinDerive
open DAG Verification

private def rules := standardRules.filter (·.id == "join.transitive-filter")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number]

private def lhsData : Table := [[1], [.null], [4], [4], [7]]
private def rhsData : Table := [[1], [4], [.null], [7], [7]]
private def data : DB := fun name => if name == "lhs" then lhsData else rhsData

/-- `lhs`.`id` joined to `rhs`.`id` on equality, with a filter on the left input. -/
private def input : MultiRoot :=
  ⟨[.join .inner (.eq (.col 0) (.col 1)) 0 1, .filter (.gt (.col 0) (.lit 2)) 0, .scan "lhs", .scan "rhs"],
   [0, 2, 0]⟩

/-- Derived filter on `rhs` for `lhs.id > 2` (`col 0` -> `col 0`). -/
private def derived : Pred := .gt (.col 0) (.lit 2)

private def expected : MultiRoot :=
  ⟨[.join .inner (.eq (.col 0) (.col 1)) 1 0, .filter derived 0, .scan "lhs", .scan "rhs"],
   [0, 2, 0]⟩

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["join.transitive-filter"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "join.transitive-filter" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "join.transitive-filter" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (db : DB) (g : Graph) (n : Node),
      (transitiveFilterExpansion.apply g n).result db g = n.exec db (read (tables db g))) ∧
    (∀ (m : MultiRoot) (db : DB), (transitiveFilterPass.run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        (request strategy true).plan.validate (request strategy true).sources ∧
      r.execute db backend = (request strategy true).plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun db g n => transitiveFilterExpansion.sound db g n,
    fun m db => transitiveFilterPass.preserves db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

end SummonDB.Tests.Coverage.PredJoinDerive
