import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.PredPushdownCte
open DAG Verification

/-- The rule under test: the registered `pred.pushdown-cte` expansion over
`filterThroughSpool`, isolated from `standardRegistry`. -/
private def ruleId : String := "pred.pushdown-cte"

private def rules : List Rule :=
  explorationRules.filter (·.id == ruleId)

private def registry : Registry := by
  exact (Registry.create rules).get (by decide)

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := registry }

private def sources : Schemas := fun _ => some [.number]

private def data : DB := fun _ => [[1], [7], [9], [.null], [7], [4]]

private def input : Graph :=
  [.filter (.eq (.col 0) (.lit 7)) 0, .tableSpool 0, .scan "items"]

private def plan : MultiRoot := ⟨input, [0]⟩

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan, sources, strategy, disabled := if enabled then [] else [ruleId] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : ruleId ∈ standardRegistry.rules.map (·.id) ∧
    rules.length = 1 := by decide

theorem sound :
    ruleId ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (p : Pred) (i : Nat) (db : DB) (g : Graph),
      eval db ([.tableSpool 0, .filter p i] ++ g) =
        (Node.tableSpool i |>.exec db (read (tables db g))).filter (test p)) ∧
    (∀ (m : MultiRoot) (db : DB),
      MultiRoot.eval db ((filterThroughSpool.expand.toPass ruleId).run m) =
        MultiRoot.eval db m) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        (request strategy true).plan.validate (request strategy true).sources ∧
      r.execute db backend = (request strategy true).plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered.1, ?_, ?_, ?_⟩
  · intro p i db g
    refine filterThroughSpool.sound p (.tableSpool i) [.tableSpool 0, .filter p i] ?_ db g
    rfl
  · intro m db
    exact MultiRoot.rebuild_correct filterThroughSpool.expand none db m
  · intro strategy db backend r hd
    refine ⟨?_, ?_, ?_⟩
    · rw [r.typed]
    · rw [r.execute_correct db backend, ← r.original]
    · exact r.execute_typed hd backend

/-- Shape of the rewrite on the one graph `filterThroughSpool` can match: a filter
whose operand is itself a `.filter` over a `.tableSpool` producer. -/
private def producer : Graph :=
  [ .filter (.eq (.col 0) (.lit 7)) 0
  , .filter (.eq (.col 0) (.lit 9)) 1
  , .tableSpool 0
  , .scan "items" ]

private def producerPlan : MultiRoot := ⟨producer, [0, 1, 0]⟩

/-- The rewritten graph keeps every filter on the consumer side and pass-through spools. -/
private def pushedGraph : Graph :=
  [ .filter (.eq (.col 0) (.lit 7)) 0
  , .filter (.eq (.col 0) (.lit 9)) 3
  , .tableSpool 0
  , .scan "items" ]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
theorem regression :
    (MultiRoot.step (filterThroughSpool.expand.toPass ruleId) producerPlan).graph = pushedGraph ∧
    (MultiRoot.step (filterThroughSpool.expand.toPass ruleId) producerPlan).roots = [0, 1, 0] ∧
    ((MultiRoot.step (filterThroughSpool.expand.toPass ruleId) producerPlan).validate
      (request .exact true).sources = some [[.number], [.number], [.number]]) := by
  decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := r.plan == plan
  let costOK := r.cost == opt.objective plan
  return shape && costOK && r.execute data == [ [[7]], [[1], [7], [9], [.null], [4]] ].take 1 &&
    r.plan.validate sources == some [[.number]]

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

def evidence : Evidence :=
  ⟨"pred.pushdown-cte", ``filterThroughSpool, ``sound, ``Optimizer.optimize, ``regression,
   "filter through tableSpool over a shared scan with NULL and duplicate rows"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.PredPushdownCte
