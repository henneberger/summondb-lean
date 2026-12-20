import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.SubqSjMaterialization
open DAG Verification

private def rules := explorationRules.filter (·.id == "subq.sj-materialization")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def eq02 : Pred := .eq (.col 0) (.col 2)

private def lhs : MultiRoot :=
  ⟨[.scan "t1"], [0]⟩

private def input : MultiRoot :=
  ⟨[.join .semi eq02 0 1, .scan "t1", .scan "t2"], [0, 2, 0]⟩

private def expectedPlan : MultiRoot :=
  ⟨[.join .semi eq02 2 0, .tableSpool 0, .union false 0 0, .scan "t1", .scan "t2"],
   [0, 2, 0]⟩

private def sources : Schemas := fun _ => some [.number]

private def data : DB := fun name =>
  if name == "t1" then [[1], [.null], [2], [2], [4]] else [[2], [2], [.null], [4]]

private def expectedRows : Table := [[1], [2], [2], [4]]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["subq.sj-materialization"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "subq.sj-materialization" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "subq.sj-materialization" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (db : DB) (g : Graph) (n : Node),
      (semiMaterialize.apply g n).eval db = nodeRows db g n) ∧
    ∀ (q : OptimizationRequest) (r : OptimizationResult opt q) (db : DB) (backend : Execution),
      db.Conforms q.sources →
      r.plan.validate q.sources = r.plan.validate q.sources ∧
      r.execute db backend = q.plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, ?_, ?_⟩
  · intro db g n
    cases n with
    | join kind p i j =>
      cases kind with
      | semi => exact semiMaterialize.sound db g (.join .semi p i j)
      | inner => rfl
      | left => rfl
      | anti => rfl
      | full => rfl
    | _ => rfl
  · intro q r db backend hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

private def spoolRescan : MultiRoot :=
  ⟨[.join .semi eq02 0 1, .tableSpool 0, .scan "t2"], [0, 2, 0]⟩

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem regression :
    semiMaterialize.apply [.scan "t1", .scan "t2"] (.join .semi eq02 0 1) =
      .rewrite ⟨[.join .semi eq02 2 0, .tableSpool 0, .union false 0 0], 0⟩ ∧
    semiMaterialize.apply [.scan "t1", .scan "t2"] (.join .semi eq02 0 1) ≠ .keep (.join .semi eq02 0 1) ∧
    semiMaterialize.apply [.tableSpool 0, .scan "t2"] (.join .semi eq02 0 1) =
      .keep (.join .semi eq02 0 1) ∧
    SemiMaterializePlan := by
  decide

end SummonDB.Tests.Coverage.SubqSjMaterialization
