import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.ExprCse
open DAG Verification

private def rules := [commonExpressionRule]

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100 }, registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number]

private def a : Expr := .col 0
private def b : Expr := .col 1
private def x : Expr := .mul a b
private def y : Expr := .add (.mul a b) (.col 0)

private def input : MultiRoot :=
  ⟨[.project [x, y] 0, .scan "items"], [0, 2, 0]⟩

/-- `a*b` occurs twice in one projection, so `expr.cse` shares it: one singleton
    projection per distinct entry, then a `.col` re-read and the deduplicated list. -/
private def shared : MultiRoot :=
  ⟨[.project [(.mul a b)] 0, .project [(.col 0 : Expr)] 0, .project [x, y] 0, .scan "items"],
   [0, 2, 4, 2]⟩

private def data : DB := fun name =>
  if name == "items" then [[1, 2], [.null, 3], [4, 4], [4, 4], [5, .null]] else []

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["expr.cse"] }

private def baselineRows : List Table :=
  [[[2, 2, 1], [.null, .null], [16, .null], [16, .null], [.null, .null]],
   [[1, 2], [.null, 3], [4, 4], [4, 4], [5, .null]],
   [[2, 2, 1], [.null, .null], [16, .null], [16, .null], [.null, .null]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "expr.cse" ∈ standardRegistry.rules.map (·.id) := by decide

theorem preserves (m : MultiRoot) (db : DB) :
    (MultiRoot.rebuild commonExpressions none m).eval db = m.eval db :=
  MultiRoot.rebuild_correct commonExpressions none db m

theorem sound :
    "expr.cse" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      (MultiRoot.rebuild commonExpressions none m).eval db = m.eval db) ∧
    ∀ (q : OptimizationRequest) (r : OptimizationResult opt q) (db : DB) (backend : Execution),
      db.Conforms q.sources →
      r.plan.validate q.sources = q.plan.validate q.sources ∧
      r.execute db backend = q.plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, preserves, ?_⟩
  intro q r db backend hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let costOK := if enabled then r.cost < opt.objective input else r.cost == opt.objective input
  return r.execute data == baselineRows && costOK

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression : MultiRoot.rebuild commonExpressions none input = shared ∧
    shared.validate sources = some [[.number, .number], [.number, .number], [.number, .number]] ∧
    shared.eval data = baselineRows := by decide

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

def evidence : Evidence :=
  ⟨"expr.cse", ``commonExpressions, ``sound, ``Optimizer.optimize, ``regression,
   "Repeated non-column expression in project and calc, shared scan, repeated roots, NULL and duplicates"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ExprCse
