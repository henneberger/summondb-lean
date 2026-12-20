import SummonDB.Optimizer
import SummonDB.Tests.Coverage

namespace SummonDB.Tests.Coverage.StreamLeftJoinRedundantOuterOnElim
open DAG Verification

private def ruleId : String := "stream.left-join-redundant-outer-on-elim"

private def rules := streamCandidateRules.filter (·.id == ruleId)

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number]

private def pEq : Pred := .eq (.col 0) (.lit 1)
private def pOther : Pred := .eq (.col 1) (.lit 2)

private def input (p q : Pred) (kind : JoinKind) (w : Nat) : MultiRoot :=
  ⟨[.filter p 0, .join kind (.and p q) 0 1, .scan "lhs", .scan "rhs"], [0, 2, 0]⟩

private def rewritten (q : Pred) (kind : JoinKind) (w : Nat) : MultiRoot :=
  ⟨[.filter pEq 0, .join kind q 0 1, .scan "lhs", .scan "rhs"], [0, 2, 0]⟩

private def request (p q : Pred) (kind : JoinKind) (w : Nat) (strategy : Strategy)
    (enabled : Bool) : OptimizationRequest :=
  { plan := input p q kind w, sources, strategy,
    disabled := if enabled then [] else [ruleId] }

private def data : DB := fun name =>
  if name == "lhs" then [[1], [.null], [4], [4]]
  else [[.null], [1], [1]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered : ruleId ∈ standardRegistry.rules.map (·.id) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sound :
    ruleId ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      ((MultiRoot.rebuild Rules.Stream.leftRedundantRule none).run m).eval db = m.eval db) ∧
    (∀ (g : Graph) (n : Nat) (db : DB),
      (Expansion.apply Rules.Stream.leftRedundantRule g n).sound db g n) ∧
    ∀ (q : OptimizationRequest) (r : OptimizationResult opt q) (db : DB)
      (backend : Execution),
      db.Conforms q.sources →
      r.plan.validate q.sources = q.plan.validate q.sources ∧
      r.execute db backend = q.plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, ?_, ?_, ?_⟩
  · intro m db
    exact (Rules.Stream.leftRedundantRule.toPass ruleId).preserves db m
  · intro g n db
    exact Rules.Stream.leftRedundantRule.sound db g n
  · intro q r db backend hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

private def shapeFor (p q : Pred) (kind : JoinKind) (w : Nat) (enabled : Bool) : Bool :=
  if enabled then
    MultiRoot.step Rules.Stream.leftRedundantRule (input p q kind w) ==
      rewritten q kind w
  else
    MultiRoot.step Rules.Stream.leftRedundantRule (input p q kind w) ==
      input p q kind w

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem regression :
    shapeFor pEq pOther .left 1 true = true ∧
    shapeFor pEq pOther .inner 0 true = true ∧
    shapeFor pEq pOther .left 1 false = true ∧
    MultiRoot.step Rules.Stream.leftRedundantRule
        (⟨[.filter pEq 0, .join .left (.and pEq pOther) 0 1, .scan "lhs", .scan "rhs"]⟩ : MultiRoot) =
      (⟨[.filter pEq 0, .join .left pOther 0 1, .scan "lhs", .scan "rhs"]⟩ : MultiRoot) ∧
    MultiRoot.step Rules.Stream.leftRedundantRule
        (⟨[.filter pOther 0, .join .left (.and pEq pOther) 0 1, .scan "lhs", .scan "rhs"]⟩ : MultiRoot) =
      (⟨[.filter pOther 0, .join .left (.and pEq pOther) 0 1, .scan "lhs", .scan "rhs"]⟩ : MultiRoot) := by
  decide

#guard (checkOptimizer opt (request pEq pOther .left 1 .exact true)) == false
#guard (checkOptimizer opt (request pEq pOther .left 1 .exact false)) == false
#guard (checkOptimizer opt (request pOther pOther .left 1 .exact true)) == false

def evidence : Evidence :=
  ⟨"stream.left-join-redundant-outer-on-elim", ``Rules.Stream.leftRedundantRule, ``sound,
   ``Optimizer.optimize, ``regression,
   "Redundant outer WHERE conjunct elimination from LEFT JOIN ON; exact, bounded 1, hep 1, disabled control, NULL/duplicates/shared scans"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.StreamLeftJoinRedundantOuterOnElim
