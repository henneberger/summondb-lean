import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.SubqUncorrelatedOnce
open DAG Verification

private def rules := Rules.Decorrelation.decorrelationRules.filter
  (·.id == "subq.uncorrelated-once")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number]

private def data : DB := fun name =>
  if name == "lhs" then [[1], [1], [Cell.null], [4], [4], [7], [Cell.null]]
  else [[1], [4], [4], [Cell.null]]

/-- Outer `lhs` at node 0, the filtered `rhs` at node 1, and the correlate on top.
The predicate reads only right-hand columns (offset 1 and above), so the right
side does not depend on the outer row. -/
private def input (kind : JoinKind) (p : Pred) : MultiRoot :=
  ⟨[.correlate kind p none 0 1, Node.scan "lhs", Node.filter (.gt (.col 0) (.lit 2)) 0], [0, 2]⟩

/-- The expected expansion: the filtered right side is bounded once by a sort
node and the correlate becomes a plain cross product under `true`. -/
private def output (kind : JoinKind) : MultiRoot :=
  ⟨[.correlate kind (.const true) none 0 1, Node.sort [] 0 (some 1) 3,
    Node.scan "lhs", Node.filter (.gt (.col 0) (.lit 2)) 0], [0, 3]⟩

private def request (kind : JoinKind) (p : Pred) (strategy : Strategy) (enabled : Bool) :
    OptimizationRequest :=
  { plan := input kind p, sources, strategy,
    disabled := if enabled then [] else ["subq.uncorrelated-once"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "subq.uncorrelated-once" ∈ standardRegistry.rules.map (·.id) := by
  decide

theorem sound :
    "subq.uncorrelated-once" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      MultiRoot.eval db ((Rules.Decorrelation.existsOnceRule.toPass
        "subq.uncorrelated-once").run m) = MultiRoot.eval db m) ∧
    ∀ (q : OptimizationRequest) (r : OptimizationResult opt q) (db : DB)
      (backend : Execution),
      db.Conforms q.sources →
      r.plan.validate q.sources = q.plan.validate q.sources ∧
      r.execute db backend = q.plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, ?_, ?_⟩
  · intro m db
    exact (Rules.Decorrelation.existsOnceRule.toPass "subq.uncorrelated-once").preserves db m
  · intro q r db backend hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

/-- Positive predicates that do not reference outer columns; `const false` is also
positive (it still has a right-side-only predicate) while `const true` is the
already-normalized form the rule keeps. -/
private def preds : List Pred :=
  [.gt (.col 1) (.lit 2), .isNull (.col 1), .notDistinct (.col 1) (.lit 4),
   .gt (.col 1) (.col 1), .const false,
   .and (.gt (.col 1) (.lit 2)) (.or (.isNull (.col 1)) (.gt (.col 1) (.col 1)))]

private def kinds : List JoinKind := [.semi, .anti]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem regression : kinds.all (fun k => preds.all (fun p =>
    let out := MultiRoot.step (Rules.Decorrelation.existsOnceRule.toPass
      "subq.uncorrelated-once") (input k p)
    out == output k)) = true := by decide

end SummonDB.Tests.Coverage.SubqUncorrelatedOnce
