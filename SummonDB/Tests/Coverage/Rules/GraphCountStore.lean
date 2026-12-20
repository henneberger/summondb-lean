import SummonDB.Rules.Graph.Registry
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.GraphCountStore
open DAG Verification SummonDB.Rules.Graph

private def ruleId : String := "graph.count-store"

private def rules := graphRules.filter (·.id == ruleId)

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100 }, registry := (Registry.create rules).get (by decide) }

private def nodeSchema : Schema := [.number, .scalar .text]

private def sources : Schemas
  | "nodes" => some nodeSchema
  | _ => none

private def countAll : Grouping := { calls := [{ fn := .count, distinct := false }] }

private def peopleCount : MultiRoot :=
  ⟨[.aggregate countAll 0,
    .filter (.eq (.col 1) (.lit (.text "Person"))) 0,
    .scan "nodes"],
   [0, 2]⟩

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := peopleCount, sources, strategy,
    disabled := if enabled then [] else [ruleId] }

private def data : DB
  | "nodes" => [[1, .text "Person"], [2, .text "Person"], [3, .text "Company"],
                [4, .text "Person"], [.null, .text "Person"]]
  | _ => []

private def expected : Table := [[Cell.num (4 : ℚ)]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered : ruleId ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    ruleId ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB),
      MultiRoot.eval db ((Postings.countStore.toPass ruleId).run m) = MultiRoot.eval db m) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        peopleCount.validate (request strategy true).sources ∧
      r.execute db backend = peopleCount.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => (Postings.countStore.toPass ruleId).preserves db m, ?_⟩
  intro strategy db backend r hd
  exact ⟨r.typed, r.execute_correct db backend, r.execute_typed hd backend⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem regression :
    (Postings.countStore.toPass ruleId).run peopleCount ≠ peopleCount ∧
    MultiRoot.validate sources ((Postings.countStore.toPass ruleId).run peopleCount) =
      MultiRoot.validate sources peopleCount ∧
    MultiRoot.eval data ((Postings.countStore.toPass ruleId).run peopleCount) =
      MultiRoot.eval data peopleCount ∧
    (peopleCount.eval data).head? = some expected := by
  refine ⟨by decide, by decide, by decide, by decide⟩

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  return r.execute data == peopleCount.eval data &&
    r.plan.validate sources == peopleCount.validate sources &&
    (if enabled then true else r.plan == peopleCount)

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

def evidence : Evidence :=
  ⟨ruleId, ``Postings.countStore, ``sound, ``Optimizer.optimize, ``regression,
   "Count from label store over scan with NULL, duplicates, empty and shared roots"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.GraphCountStore
