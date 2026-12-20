import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.SetopJoinDistribute
open DAG Verification

/-- The registered rule under test, isolated from `standardRegistry`. -/
private def rules := setOperationFamily.filter (·.id == "setop.join-distribute")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100 }, registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number]

private def data : DB := fun name =>
  match name with
  | "a" => [[1], [4], [4]]
  | "b" => [[1], [9]]
  | "c" => [[1], [4], [9], [4], [9]]
  | _ => []

private def predicate : Pred := .eq (.col 0) (.col 1)

private def input (kind : JoinKind) (p : Pred := predicate) : MultiRoot :=
  ⟨[.join kind p 0 2, .union true 0 1, .scan "a", .scan "b", .scan "c"], [0, 4, 2, 0]⟩

private def expanded (kind : JoinKind) (p : Pred := predicate) : MultiRoot :=
  ⟨[.union true 0 1, .join kind p 3 4, .join kind p 2 4,
    .join kind p 0 4, .scan "a", .scan "b", .scan "c"], [0, 6, 5, 0]⟩

private def request (kind : JoinKind) (p : Pred) (strategy : Strategy) (enabled : Bool) :
    OptimizationRequest :=
  { plan := input kind p, sources, strategy,
    disabled := if enabled then [] else ["setop.join-distribute"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered : "setop.join-distribute" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "setop.join-distribute" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), ((joinDistributeRule.toPass
        "setop.join-distribute").run m).eval db = m.eval db) ∧
    ∀ (q : OptimizationRequest) (r : OptimizationResult opt q) (db : DB) (backend : Execution),
      db.Conforms q.sources →
      r.plan.validate q.sources = q.plan.validate q.sources ∧
      r.execute db backend = q.plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => (joinDistributeRule.toPass "setop.join-distribute").preserves db m, ?_⟩
  intro q r db backend hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem regression :
    MultiRoot.step (joinDistributeRule.toPass "setop.join-distribute")
      (input .inner) == expanded .inner := by
  decide

end SummonDB.Tests.Coverage.SetopJoinDistribute
