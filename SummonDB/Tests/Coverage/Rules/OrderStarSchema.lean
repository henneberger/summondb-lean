import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.OrderStarSchema
open DAG Verification

private def rules := orderStrategyRules.filter (·.id == "order.star-schema")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

/-- The real witness: a fact input referenced by three semi-join dimension edges,
with the fact listed last in the emitted star DAG. -/
private def input : MultiRoot :=
  ⟨[.join .semi (.eq (.col 0) (.col 1)) 0 5,
    .join .semi (.eq (.col 0) (.col 1)) 0 3,
    .join .semi (.eq (.col 0) (.col 1)) 0 1,
    .values [.number] [[1],[1],[.null],[2],[3],[4]],
    .values [.number] [[1],[1],[2],[3]],
    .values [.number] [[1],[2]],
    .values [.number] [[1]]], [0, 1, 0]⟩

/-- The dimension with the smallest certified cardinality bound is applied last,
so the emitter places its semi join at the head of the star block. -/
private def expected : MultiRoot :=
  ⟨[.join .semi (.eq (.col 0) (.col 1)) 2 3,
    .join .semi (.eq (.col 0) (.col 1)) 1 2,
    .join .semi (.eq (.col 0) (.col 1)) 0 1,
    .values [.number] [[1],[1],[.null],[2],[3],[4]],
    .values [.number] [[1],[1],[2],[3]],
    .values [.number] [[1],[2]],
    .values [.number] [[1]]], [0, 1, 0]⟩

private def data : DB := fun _ =>
  input.graph.tables.map (fun t => t.eval dataRows)
where
  dataRows : DB := fun _ => []

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources := fun _ => some [.number], strategy,
    disabled := if enabled then [] else ["order.star-schema"] }

private def expectedRows : Table :=
  [[1],[1]]
private def rootRows : List Table :=
  [expectedRows, [[1],[1],[2]], expectedRows]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "order.star-schema" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "order.star-schema" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources = input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy false)),
      db.Conforms (request strategy false).sources →
      r.plan = input ∧ r.execute db backend = input.eval db := by
  refine ⟨registered, ?_, ?_⟩
  · intro strategy db backend r hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd
  · intro strategy db backend r hd
    have hdis : (request strategy false).disabled = ["order.star-schema"] := rfl
    have hnone : opt.registry.rules.filter (fun x => !(["order.star-schema"]).contains x.id) = [] := by
      decide
    have hplan : r.plan = input := by
      have := r.original
      rw [r.execute_correct] at this
      exact this
    exact ⟨hplan, by rw [r.execute_correct, hplan]; exact r.input.eval_sound hd⟩

private def starRule : Rule :=
  rules.head (by decide)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem regression :
    MultiRoot.step starRule.expansion input = expected ∧
    expected.validate (request .exact true).sources = some [[.number], [.number], [.number]] ∧
    input.eval data = expected.eval data := by decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == expected else r.plan == input
  let costOK := if enabled then r.cost < opt.objective input else r.cost == opt.objective input
  let rows := if enabled then rootRows else rootRows
  return shape && costOK && r.execute data == rows &&
    r.plan.validate (request strategy enabled).sources == some [[.number],[.number],[.number]]

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

#guard check .exact true ∧
  (input.graph.length = 7) ∧
  (match input.graph[0]? with | some (.join .semi (.eq (.col 0) (.col 1)) 0 5) => true | _ => false) ∧
  (match expected.graph[0]? with | some (.join .semi (.eq (.col 0) (.col 1)) 2 3) => true | _ => false)

def evidence : Evidence :=
  ⟨"order.star-schema", ``orderStrategyRules, ``sound, ``Optimizer.optimize, ``regression,
   "Semi-join star detection orders three certified-size dimensions before the shared fact input, with repeated roots, NULLs and duplicates; disabled control keeps the input plan"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.OrderStarSchema
