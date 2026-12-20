import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.PredPushdownAgg
open DAG Verification

private def grp : Grouping := { keys := [.col 0], sets := none, calls := [{ fn := .count }] }
private def kw : Pred := .eq (.col 0) (.lit (.num 2))
private def input : MultiRoot := ⟨[.filter kw 0, .aggregate grp 0, .scan "t"], [0, 2, 0]⟩
private def pushed : MultiRoot :=
  ⟨[.aggregate grp 0, .filter kw 1, .values [] [], .scan "t"], [0, 3, 0]⟩
private def rules := explorationRules.filter (·.id == "pred.pushdown-agg")
private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }
private def sources : Schemas := fun _ => some [.number]
private def data : DB := fun _ => [[.num 1], [.num 2], [.num 2], [.null]]
private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources := sources, strategy,
    disabled := if enabled then [] else ["pred.pushdown-agg"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered : "pred.pushdown-agg" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "pred.pushdown-agg" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (db : DB), MultiRoot.eval db
        ((filterThroughGrouping.expand.toPass "pred.pushdown-agg").run input) = MultiRoot.eval db input) ∧
    (∀ (q : OptimizationRequest) (r : OptimizationResult opt q) (db : DB) (backend : Execution),
      db.Conforms q.sources →
      r.plan.validate q.sources = q.plan.validate q.sources ∧
      r.execute db backend = q.plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas) := by
  refine ⟨registered, fun db => (filterThroughGrouping.expand.toPass "pred.pushdown-agg").preserves db input, ?_⟩
  intro q r db backend hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

theorem regression :
    MultiRoot.step (filterThroughGrouping.expand.toPass "pred.pushdown-agg") input = pushed ∧
    pushed.validate sources = some [[.number, .number], [.number], [.number, .number]] := by decide

private def expected : List Table :=
  [[[.num 2, .num 2]], [[.num 1], [.num 2], [.num 2], [.null]], [[.num 2, .num 2]]]

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let plan := if enabled then pushed else input
  let baseline := opt.objective input
  return r.plan == plan &&
    r.execute data == expected &&
    r.plan.validate sources == some [[.number, .number], [.number], [.number, .number]] &&
    (if enabled then r.cost < baseline else r.cost == baseline)

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

def evidence : Evidence :=
  ⟨"pred.pushdown-agg", ``filterThroughGrouping, ``sound, ``Optimizer.optimize, ``regression,
   "Filter on a grouping key pushed below aggregation with a shared scan and repeated roots"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.PredPushdownAgg
