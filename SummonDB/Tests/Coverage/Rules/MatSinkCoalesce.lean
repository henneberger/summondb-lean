import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.MatSinkCoalesce
open DAG Verification

private def rules := materializationExtendedRules.filter (·.id == "mat.sink-coalesce")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def item : Node := .scan "orders"
private def broad : Pred := .gt (.col 0) (.lit 35)
private def narrow : Pred := .ge (.col 0) (.lit 60)

/-- Q1 and Q2 both scan the same upstream relation and end in different filters. -/
private def input : MultiRoot :=
  ⟨[.union true 0 1, .filter narrow 2, .filter broad 2, item], [0, 0]⟩

/-- Inline node indices follow the expansion's fragment ordering. -/
private def expectedNodes : List Node :=
  [.filter narrow 0, .filter broad 0, item, .filter (.or broad narrow) 0,
   .tableSpool 0, .filter broad 3, .filter narrow 2, .union true 0 1]

private def expected : MultiRoot :=
  ⟨expectedNodes, [0, 0]⟩

private def sources : Schemas := fun _ => some [.number]

/-- Orders with NULL, duplicate and both-side-of-threshold rows. -/
private def data : DB := fun name =>
  if name == "orders" then [[.null], [10], [40], [40], [60], [61], [61]] else []

private def q1Rows : Table := [[40], [40], [60], [61], [61]]
private def q2Rows : Table := [[60], [61], [61]]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["mat.sink-coalesce"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "mat.sink-coalesce" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "mat.sink-coalesce" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (coalesce.run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
          input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => coalesce.preserves db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-- The registered expansion fires exactly on two distinct filters over one shared
    upstream node, and leaves near misses untouched. -/
theorem substitution :
    coalesce.apply
        ⟨[.union true 0 1, .filter narrow 2, .filter broad 2, item], [0]⟩ 0 = ⟨expectedNodes, 0⟩ ∧
    coalesce.apply ⟨[.union true 0 1, .filter narrow 2, .filter broad 2, item], [0]⟩ 1 = .keep 1 ∧
    coalesce.apply ⟨[.union true 0 1, .filter broad 2, .filter broad 2, item], [0]⟩ 0 =
      .keep 0 ∧
    coalesce.apply ⟨[.union true 0 1, .filter narrow 2, .filter broad 3, item, .scan "other"], [0]⟩ 0 =
      .keep 0 ∧
    coalesce.apply ⟨[.union false 0 1, .filter narrow 2, .filter broad 2, item], [0]⟩ 0 = .keep 0 := by
  decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == expected else r.plan == input
  let costOK := if enabled then r.cost < opt.objective input else r.cost == opt.objective input
  return shape && costOK && r.execute data == [q1Rows, q2Rows] &&
    r.plan.validate sources == some [[.number], [.number]]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression :
    MultiRoot.step coalesce input = expected ∧
    expected.validate sources = some [[.number], [.number]] ∧
    input.validate sources = some [[.number], [.number]] := by decide

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/-- No coalescing when the two residuals coincide: the sink is not shared. -/
#guard Id.run do
  let g : MultiRoot := ⟨[.union true 0 1, .filter broad 2, .filter broad 2, item], [0, 0]⟩
  let req : OptimizationRequest :=
    { plan := g, sources, strategy := .exact,
      disabled := (standardRegistry.rules.map (·.id)).filter (· != "mat.sink-coalesce") }
  let some r := opt.optimize req | return false
  return r.plan == g && r.execute data == [q1Rows, q1Rows]

def evidence : Evidence :=
  ⟨"mat.sink-coalesce", ``Rules.Materialization.coalesce, ``sound, ``Optimizer.optimize, ``regression,
   "Two filter-only queries over one shared scan coalesce into a disjunctive sink with ordered residuals; exact/bounded/hep and disabled control"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.MatSinkCoalesce
