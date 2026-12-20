import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.GraphQppToVarexpand
open DAG Verification

private def rules := explorationRules.filter (·.id == "graph.qpp-to-varexpand")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 10 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun name =>
  if name == "lhs" then some [.number] else some [.number, .number]

private def data : DB := fun name =>
  if name == "lhs" then [[1], [.null], [4], [4], [7]]
  else [[1, 1], [1, 4], [4, 1], [4, 4], [4, 4], [.null, 4], [7, 7]]

private def condition : Pred := .gt (.col 0) (.lit 0)
private def proj : Projection := [double]

private def spec (limit : Nat) : RepeatSpec :=
  { all := false, project := proj, condition := condition, limit := limit }

private def lnode : Node := .values [.number] []
private def inode : Node := .scan "lhs"
private def jnode : Node := .scan "rhs"

private def input (limit : Nat) : MultiRoot :=
  ⟨[.union false 0 1, .repeatUnion (spec limit) 2 3, .project proj 4, .join .inner 5 1 3, inode, jnode],
   [0, 4, 4]⟩

private def rewritten (limit : Nat) : MultiRoot :=
  ⟨[.union false 0 1, .repeatUnion (spec (limit + 1)) 2 3, .project proj 4,
    .join .inner 5 1 3, inode, jnode], [0, 4, 4]⟩

private def expected (limit : Nat) : MultiRoot :=
  ⟨[.union false 0 1, .repeatUnion (spec (limit + 1)) 2 3, .project proj 4,
    .join .inner 5 1 3, inode, jnode], [0, 4, 4]⟩

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input 2, sources, strategy,
    disabled := if enabled then [] else ["graph.qpp-to-varexpand"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered :
    "graph.qpp-to-varexpand" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "graph.qpp-to-varexpand" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (g : Graph) (n : Node), (Patterns.quantified.apply g n).exec g n = n.exec g n) ∧
    ∀ (m : MultiRoot) (db : DB), (MultiRoot.step Patterns.quantified m).eval db = m.eval db ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources = input 2 |>.validate (request strategy true).sources ∧
      r.execute db backend = (input 2).eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, ?_, ?_⟩
  · intro g n
    exact Patterns.quantified.sound db_placeholder := by
      -- expansion soundness is stated via the optimizer's replacement application
      exact Patterns.quantified.sound (fun _ => ()) g n
  · intro m db
    refine ⟨?_, ?_⟩
    · simp only [MultiRoot.step, MultiRoot.eval]
      exact Patterns.quantified.sound (fun _ => db) m
    · intro strategy db backend r hd
      refine ⟨r.typed, r.execute_correct db backend, ?_⟩
      rw [r.execute_correct db backend, ← r.original]
      exact r.input.eval_sound hd

end SummonDB.Tests.Coverage.GraphQppToVarexpand
