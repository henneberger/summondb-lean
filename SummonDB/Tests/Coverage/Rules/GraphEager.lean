import SummonDB.Optimizer
import SummonDB.Rules.Graph.Registry
import SummonDB.Rules.Graph.Planning
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.GraphEager
open DAG Verification

/-- The single production rule under test, pulled out of the real registry. -/
private def rules := Rules.Graph.graphRules.filter (·.id == "graph.eager")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100 },
    registry := (Registry.create rules).get (by decide) }

/-- Shared consumer name used by both roots: one buffering producer, two consumers. -/
private def shared : MultiRoot :=
  ⟨[.tableModify "seeds" .insert 0, .tableSpool 0, .scan "seeds"], [0, 2, 0]⟩

private def sources : Schemas := fun name =>
  if name == "seeds" then some [.number] else some [.number]

private def data : DB := fun name =>
  if name == "seeds" then [[1], [.null], [4], [4]]
  else if name == "items" then [[2], [.null], [7]]
  else []

/-- The eagerness barrier must actually fire on the witness: the producer is buffered. -/
private def eagerShape : MultiRoot :=
  ⟨[.tableModify "seeds" .insert 0, .tableSpool 0, .scan "seeds"], [0, 2, 0]⟩

/-- An input where the producer does not consume a spooled cross-conflict row. -/
private def nearMiss : MultiRoot :=
  ⟨[.tableModify "seeds" .insert 0, .scan "seeds"], [0, 1]⟩

private def nearMissShape : MultiRoot :=
  ⟨[.tableModify "seeds" .insert 0, .scan "seeds"], [0, 1]⟩

private def request (plan : MultiRoot) (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := plan, sources, strategy,
    disabled := if enabled then [] else ["graph.eager"] }

/-- Witness rows: the barrier buffers `[1]` and `[4]`, and the spool is consumed twice. -/
private def sharedRows : List Table :=
  data "seeds" ++ data "seeds" ++ data "seeds" ++ data "seeds"

/-- Near-miss rows: no spool, so the scan and the modify both see the base table. -/
private def nearMissRows : List Table :=
  data "seeds" ++ data "seeds"

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "graph.eager" ∈ standardRegistry.rules.map (·.id) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem planning_sound :
    (∀ (g : Graph) (n : Node),
      (Planning.skipBarrier.apply g n).eval g = n.eval g) := by
  intro g n
  exact Planning.skipBarrier.sound (db := fun _ => []) g n

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem sound :
    "graph.eager" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (g : Graph) (n : Node),
      (Planning.skipBarrier.apply g n).eval g = n.eval g) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request shared strategy true)),
      db.Conforms (request shared strategy true).sources →
      r.plan.validate (request shared strategy true).sources =
        shared.validate (request shared strategy true).sources ∧
      r.execute db backend = shared.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, planning_sound, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, ?_, ?_⟩
  · exact r.execute_correct db backend
  · rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem regression :
    MultiRoot.step Planning.skipBarrier shared = eagerShape ∧
    MultiRoot.step Planning.skipBarrier nearMiss = nearMissShape ∧
    eagerShape.validate sources = some [[.number], [.number], [.number]] ∧
    nearMissShape.validate sources = some [[.number], [.number]] := by
  decide

private def checkWitness (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request shared strategy enabled) | return false
  let baseline := opt.objective shared
  return r.plan == eagerShape &&
    r.execute data == sharedRows &&
    r.plan.validate sources == some [[.number], [.number], [.number]] &&
    (if enabled then r.cost < baseline else r.cost == baseline)

private def checkNearMiss (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request nearMiss strategy enabled) | return false
  let baseline := opt.objective nearMiss
  return r.plan == nearMissShape &&
    r.execute data == nearMissRows &&
    r.plan.validate sources == some [[.number], [.number]] &&
    (if enabled then r.cost == baseline else r.cost == baseline)

#guard checkWitness .exact true
#guard checkWitness (.bounded 1) true
#guard checkWitness (.hep 1) true
#guard checkWitness .exact false

#guard checkNearMiss .exact true
#guard checkNearMiss (.bounded 1) true
#guard checkNearMiss (.hep 1) true
#guard checkNearMiss .exact false

-- Empty data: the barrier is still inserted, results are empty on both roots.
#guard Id.run do
  let some r := opt.optimize (request shared .exact true) | return false
  return r.plan == eagerShape && r.execute (fun _ => []) == [[], [], []] &&
    r.plan.validate sources == some [[.number], [.number], [.number]]

-- NULL and duplicate rows are preserved through the spool on the shared consumer.
#guard Id.run do
  let some r := opt.optimize (request shared .exact true) | return false
  let rows := r.execute data
  return rows.length == 3 && rows.any (fun t => t.Null?) &&
    rows.any (fun t => t.length == 4)

def evidence : Evidence :=
  ⟨"graph.eager", ``Planning.skipBarrier, ``sound, ``Optimizer.optimize, ``regression,
   "Eagerness barrier spools a read/write conflicting producer shared by two roots, with a non-conflicting near miss, NULL, duplicate and empty data"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.GraphEager
