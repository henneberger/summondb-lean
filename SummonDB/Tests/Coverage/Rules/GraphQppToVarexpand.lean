import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

/-! Coverage for `graph.qpp-to-varexpand`.

The registered rule `graph.qpp-to-varexpand` widens the iteration bound of a bounded
`repeatUnion` (`limit ↦ limit + 1`) when it sits under a set `union false` whose other
input is a projection of an endpoint join over the same loop. `Patterns.quantified.sound`
shows the widened loop reproduces the concatenation semantics of the set union exactly, so
the rewritten multi-root plan is equivalent for every database. -/

namespace SummonDB.Tests.Coverage.GraphQppToVarexpand
open DAG Verification SummonDB.Rules.Graph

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
private def projected : List Expr := [.mul (.col 0) (.lit 2)]

private def spec (limit : Nat) : Iteration :=
  { condition := condition, project := projected, all := false, limit := limit }

private def graph (limit : Nat) (unionAll : Bool) (es : List Expr) : Graph :=
  [.union unionAll 2 0, .project es 0, .join .inner condition 0 2,
   .repeatUnion (spec limit) 0 1, .scan "lhs", .scan "rhs"]

private def input (limit : Nat) : MultiRoot := ⟨graph limit false projected, [0, 4, 4]⟩

private def rewritten (limit : Nat) : MultiRoot :=
  ⟨[.repeatUnion (spec (limit + 1)) 3 4, .project projected 0, .join .inner condition 0 2,
    .repeatUnion (spec limit) 0 1, .scan "lhs", .scan "rhs"], [0, 4, 4]⟩

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input 2, sources, strategy,
    disabled := if enabled then [] else ["graph.qpp-to-varexpand"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered :
    "graph.qpp-to-varexpand" ∈ standardRegistry.rules.map (·.id) := by decide

theorem expansionSound (g : Graph) (n : Node) :
    (Patterns.quantified.apply g n).result (fun _ => []) g =
      n.exec (fun _ => []) (read (tables (fun _ => []) g)) :=
  Patterns.quantified.sound (fun _ => []) g n

theorem sound :
    "graph.qpp-to-varexpand" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (m.rebuild Patterns.quantified none).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        (input 2).validate (request strategy true).sources ∧
      r.execute db backend = (input 2).eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => MultiRoot.rebuild_correct Patterns.quantified none db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

private def bagInput : MultiRoot := ⟨graph 2 true projected, [0, 4, 4]⟩
private def mismatched : MultiRoot := ⟨graph 2 false [.col 0], [0, 4, 4]⟩
private def limitZero : MultiRoot := ⟨graph 0 false projected, [0, 4, 4]⟩
private def rewrittenZero : MultiRoot :=
  ⟨[.repeatUnion (spec 1) 3 4, .project projected 0, .join .inner condition 0 2,
    .repeatUnion (spec 0) 0 1, .scan "lhs", .scan "rhs"], [0, 4, 4]⟩

theorem regression :
    (input 2).rebuild Patterns.quantified none = rewritten 2 ∧
    bagInput.rebuild Patterns.quantified none = bagInput ∧
    mismatched.rebuild Patterns.quantified none = mismatched ∧
    limitZero.rebuild Patterns.quantified none = rewrittenZero ∧
    (rewritten 2).eval data = (input 2).eval data ∧
    rewrittenZero.eval data = limitZero.eval data := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_⟩
  · exact MultiRoot.rebuild_correct Patterns.quantified none data (input 2)
  · exact MultiRoot.rebuild_correct Patterns.quantified none data limitZero

#guard (rewritten 2).eval data == (input 2).eval data
#guard rewrittenZero.eval data == limitZero.eval data

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let ok := if enabled then (r.plan == rewritten 2 || r.plan == input 2) else r.plan == input 2
  let baseline := opt.objective (input 2)
  return ok && r.execute data == (input 2).eval data &&
    r.cost <= baseline &&
    r.plan.validate (request strategy enabled).sources ==
      (input 2).validate (request strategy enabled).sources

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

def evidence : Evidence :=
  ⟨"graph.qpp-to-varexpand", ``Patterns.quantified, ``sound, ``Optimizer.optimize, ``regression,
   "Widening a bounded repeatUnion under a set union with a projected endpoint join over shared scans and repeated roots"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.GraphQppToVarexpand
