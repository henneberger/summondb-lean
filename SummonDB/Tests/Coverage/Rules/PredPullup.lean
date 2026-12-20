import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.PredPullup
open DAG Verification

private def rules := explorationRules.filter (·.id == "setop.factor-union")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 500 },
    registry := (Registry.create rules).get (by decide) }

private def p : Pred := .gt (.col 0) (.lit 0)
private def q : Pred := .gt (.lit 0) (.col 0)

/-- Multi-root DAG with a common filter above both branches of a UNION,
repeated root `0`, and shared scan `3`. -/
private def input : MultiRoot :=
  ⟨[ .union false 0 1
   , .filter p 1
   , .filter p 1
   , .scan "a"
   , .scan "b" ], [0, 3, 0]⟩

private def sources : Schemas := fun _ => some [.number]

/-- Concrete data with duplicates, NULLs, boundary `0`, and positive values. -/
private def data : DB := fun name =>
  if name == "a" then [[1], [.null], [0], [4], [4]]
  else [[0], [4], [5], [.null], [-2]]

private def expectedRows : Table := [[1], [4], [5]]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["setop.factor-union"] }

private def expected : MultiRoot :=
  MultiRoot.step (factorUnionRule.toPass "setop.factor-union") input

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "setop.factor-union" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "setop.factor-union" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (db : DB) (g : Graph) (n : Node),
      (factorUnionRule.apply g n).result db g = n.exec db (read (tables db g))) ∧
    (∀ (db : DB) (m : MultiRoot), (m.rebuild factorUnionRule none).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources = input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, factorUnionRule.sound,
    fun db m => MultiRoot.rebuild_correct factorUnionRule none db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

-- Positive rewrite shape and negative controls (mismatched predicates, only one branch filtered).
set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression :
    let g := input.graph.tail
    let mismatch : Graph := [.filter p 1, .filter q 1, .scan "a", .scan "b"]
    let oneSided : Graph := [.filter p 1, .scan "b", .scan "a"]
    (factorUnionRule.apply g (.union false 0 1)).nodes = [.filter p 0, .union false 2 3] &&
    (factorUnionRule.apply mismatch (.union false 0 1)).nodes = [.union false 0 1] &&
    (factorUnionRule.apply oneSided (.union false 0 1)).nodes = [.union false 0 1] &&
    expected.validate sources = some [[.number], [.number], [.number]] := by decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let costOK := r.cost == opt.objective input && opt.objective input < opt.objective expected
  return r.plan == input && costOK &&
    r.execute data == [expectedRows, data "a", expectedRows] &&
    expected.eval data == [expectedRows, data "a", expectedRows] &&
    r.plan.validate sources == some [[.number], [.number], [.number]]

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

-- Empty-table boundary: both branches empty yields empty output.
#guard Id.run do
  let emptyDB : DB := fun _ => []
  let some r := opt.optimize (request .exact true) | return false
  return r.execute emptyDB == [[], [], []]

-- Disabled control via standardRegistry schedule.
#guard (standardRegistry.schedule ["setop.factor-union"]).all (·.id != "setop.factor-union")

def evidence : Evidence :=
  ⟨"pred.pullup", ``factorUnionRule, ``sound, ``Optimizer.optimize, ``regression,
   "Common filter pulled above UNION with repeated roots, shared scan, NULL, boundary, empty, and duplicate rows"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.PredPullup
