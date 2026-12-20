import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.MatOppoPlan
open DAG Verification Rules.Materialization

private def rules := explorationRules.filter (·.id == "mat.oppo-plan")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun _ => some [.number]

private def item : Node := .scan "items"

private def data : DB := fun _ => [[1], [.null], [4], [4], [7]]

private def optional (v : Cell) : Pred := .or (.isNull (.lit v)) (.eq (.col 0) (.lit v))

private def bound : Pred := .eq (.col 0) (.lit 4)

private def input (v : Cell) : MultiRoot := ⟨[.filter (optional v) 0, item], [0, 1]⟩

private def filtered : MultiRoot := ⟨[.filter bound 0, item], [0, 1]⟩

private def request (v : Cell) (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input v, sources, strategy,
    disabled := if enabled then [] else ["mat.oppo-plan"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered : "mat.oppo-plan" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "mat.oppo-plan" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      ((optionalParam.toPass "mat.oppo-plan").run m).eval db = m.eval db) ∧
    ∀ (v : Cell) (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request v strategy true)),
      db.Conforms (request v strategy true).sources →
      r.plan.validate (request v strategy true).sources = (request v strategy true).plan.validate
        (request v strategy true).sources ∧
      r.execute db backend = (request v strategy true).plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => (optionalParam.toPass "mat.oppo-plan").preserves db m, ?_⟩
  intro v strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem substitution :
    optionalParam.apply [item] (.filter (optional (.num 4)) 0) =
      .keep (.filter (.eq (.col 0) (.lit (.num 4))) 0) ∧
    optionalParam.apply [item] (.filter (optional .null) 0) = .bypass 0 := by
  exact ⟨rfl, rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem regression :
    (input (.num 4)).validate sources = some [[.number], [.number]] ∧
    (input .null).validate sources = some [[.number], [.number]] ∧
    filtered.validate sources = some [[.number], [.number]] := by decide

private def check (strategy : Strategy) (enabled : Bool) (v : Cell) : Bool := Id.run do
  let some r := opt.optimize (request v strategy enabled) | return false
  let baseline := opt.objective (input v)
  return r.execute data == (input v).eval data &&
    r.plan.validate sources == some [[.number], [.number]] &&
    r.cost ≤ baseline

#guard check .exact true (.num 4)
#guard check (.bounded 1) true (.num 4)
#guard check (.hep 1) true (.num 4)
#guard check .exact false (.num 4)
#guard check .exact true .null
#guard check (.bounded 1) true .null
#guard check (.hep 1) true .null
#guard check .exact false .null

def evidence : Evidence :=
  ⟨"mat.oppo-plan", ``optionalParam, ``sound, ``Optimizer.optimize, ``regression,
   "Catch-all optional parameter predicates over a shared scan, including NULL and non-NULL bindings with repeated rows"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.MatOppoPlan
