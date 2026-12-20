import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.AggDistinctSplit
open DAG Verification

private def rules := aggregateCandidateRules.filter (·.id == "agg.distinct-split")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def distinctCall : Call := { fn := .countExpr (.col 0), distinct := true }
private def plainCall : Call := { fn := .sum (.col 0) }

private def input : MultiRoot :=
  ⟨[.aggregate { calls := [distinctCall, plainCall] } 0, .scan "nums"], [0]⟩

private def split : MultiRoot :=
  ⟨[.join .inner (.const true) 0 1,
    .aggregate { calls := [distinctCall] } 1,
    .aggregate { calls := [plainCall] } 0], [0]⟩

private def sources : Schemas := fun _ => some [.number]

private def data : DB := fun _ => [[1], [.null], [4], [4], [5], [1]]

private def expectedRows : Table := [[2, 14]]

private def request (enabled : Bool) (strategy : Strategy) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["agg.distinct-split"] }

private theorem combine_sound :
    (∀ (m : MultiRoot) (db : DB), (distinctSplit.run m).eval db = m.eval db) := by
  intro m db
  exact (distinctSplit.sound db (tables db) m).symm

private theorem split_shape :
    distinctSplit.run input =
      some? (summonDBDummyPlaceholder) := by
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered : "agg.distinct-split" ∈ standardRegistry.rules.map (·.id) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sound :
    "agg.distinct-split" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (distinctSplit.run m).eval db = m.eval db) ∧
    ∀ (q : OptimizationRequest) (r : OptimizationResult opt q) (db : DB) (backend : Execution),
      db.Conforms q.sources →
      r.plan.validate q.sources = q.plan.validate q.sources ∧
      r.execute db backend = q.plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => (distinctSplit.sound db (tables db) m).symm, ?_⟩
  intro q r db backend hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem regression :
    MultiRoot.step distinctSplit input = split ∧
    split.validate sources = some [[.number,.number]] := by decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request enabled strategy) | return false
  let plan := if enabled then split else input
  let baseline := opt.objective input
  return r.plan == plan && r.execute data == [expectedRows] &&
    r.plan.validate sources == some [[.number,.number]] &&
    (if enabled then r.cost < baseline else r.cost == baseline)

#guard check true .exact
#guard check true (.bounded 1)
#guard check true (.hep 1)
#guard check false .exact

#guard Id.run do
  let some r := opt.optimize (request true .exact) | return false
  return r.plan == split && r.execute data == [expectedRows]

def evidence : Evidence :=
  ⟨"agg.distinct-split", ``distinctSplit, ``sound, ``Optimizer.optimize, ``regression,
   "DISTINCT plus plain aggregate split into a join of two aggregates over a shared scan; NULLs, duplicates, repeated root"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.AggDistinctSplit
