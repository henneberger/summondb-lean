import SummonDB.Optimizer
import SummonDB.Rules.Graph.Registry
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.RecReach
open DAG Verification SummonDB.Rules.Graph

private def ruleId : String := "rec.reach"
private def rules := standardRules.filter (·.id == ruleId)

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def sources : Schemas := fun name =>
  if name == "knows" then some [.number, .number]
  else some [.number]

private def data : DB := fun name =>
  if name == "knows" then [[1, 2], [1, 3], [2, 3], [3, 4], [.null, 1]]
  else [[1], [2]]

private def walk : Iteration :=
  { condition := .eq (.col 0) (.col 1), project := [.col 2], all := true, limit := 2 }

private def input : MultiRoot :=
  ⟨[.join .semi (.eq (.col 0) (.col 1)) 0 2,
    .repeatUnion walk 0 1,
    .scan "seeds",
    .scan "knows"],
   [0, 2, 0]⟩

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else [ruleId] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : ruleId ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    ruleId ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      ((Traversal.reach.toPass ruleId).run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => (Traversal.reach.toPass ruleId).preserves db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

theorem regression :
    input.validate sources = some [[.number], [.number], [.number]] := by decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let baseline := opt.objective input
  return (r.cost ≤ baseline) &&
    r.execute data == input.eval data &&
    r.plan.validate sources == some [[.number], [.number], [.number]]

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

def evidence : Evidence :=
  ⟨"rec.reach", ``Traversal.reach, ``sound, ``Optimizer.optimize, ``regression,
   "Semi-join over recursive reachability converts ALL closure to DISTINCT with NULL and shared scans"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.RecReach
