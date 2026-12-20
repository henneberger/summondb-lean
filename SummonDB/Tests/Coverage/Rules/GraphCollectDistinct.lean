import SummonDB.Optimizer
import SummonDB.Rules.Graph.Registry
import SummonDB.Tests.Graph.Independent
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.GraphCollectDistinct

open DAG Verification
open SummonDB.Rules.Graph

private def ruleId : String := "graph.collect-distinct"

private def rules : List Rule :=
  graphRules.filter (·.id == ruleId)

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def scanSchema : Schema := [.number]

private def sources : Schemas
  | "xs" => some scanSchema
  | _ => none

private def database : DB
  | "xs" => [[1], [.null], [1], [2], [.null]]
  | _ => []

private def inner : Node := .values scanSchema [[.number 1], [.null], [.number 1], [.number 2]]

private def input : MultiRoot :=
  ⟨[.union false 0 0, .filter (.neg (.isNull (.col 0))) 0, .uncollect 0 false 0, inner],
   [0, 3, 0]⟩

private def output : MultiRoot :=
  ⟨[.union false 0 0, .filter (.neg (.isNull (.col 0))) 0, .uncollect 0 false 0,
    .union false 0 0], [0, 3, 0]⟩

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources := fun _ => some scanSchema, strategy,
    disabled := if enabled then [] else [ruleId] }

private def expectedRows : Table := InputRows
  where
    InputRows := [[1], [2]]

private def expected : List Table :=
  [expectedRows, [[.number 1], [.null], [.number 1], [.number 2]],
    [.number 1], [.null], [.number 1], [.number 2]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered :
    graphRules.any (fun r => r.id == ruleId) = true ↔
      (standardRegistry.rules.map (·.id)).contains ruleId = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered' : ruleId ∈ standardRegistry.rules.map (·.id) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sound :
    ruleId ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (Sparse.distinctCollection.run m).eval db = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered', Sparse.distinctCollection.sound, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
private theorem collect_distinct_applies :
    (Sparse.distinctCollection.run input) = (⟨[.union false 0 0,
      .filter (.neg (.isNull (.col 0))) 0, .uncollect 0 false 0,
      .union false 3 3], 0⟩ : Replacement.Result) := by decide

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
private theorem near_misses :
    (Sparse.distinctCollection.run ⟨[.union false 0 1,
       .filter (.neg (.isNull (.col 0))) 0, .uncollect 0 false 0, inner], [0, 3, 0]⟩).dag? = none ∧
    (Sparse.distinctCollection.run ⟨[.union true 0 0,
       .filter (.neg (.isNull (.col 0))) 0, .uncollect 0 false 0, inner], [0, 3, 0]⟩).dag? = none := by
  decide

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
theorem regression :
    (Sparse.distinctCollection.run input).changed = true ∧
    (MultiRoot.step Sparse.distinctCollection input).validate
      (request .exact true).sources = some [scanSchema, scanSchema, scanSchema, scanSchema] := by
  decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == output else r.plan == input
  let costOK := if enabled then r.cost < opt.objective input else r.cost == opt.objective input
  return shape && costOK &&
    r.execute database == (if enabled then expected else [database "xs", database "xs", database "xs", database "xs"]) &&
    r.plan.validate (request strategy enabled).sources == some [scanSchema, scanSchema, scanSchema, scanSchema]

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false
#guard check (.bounded 1) false
#guard check (.hep 1) false
#guard (Sparse.distinctCollection.run input) != Replacement.result.keep input
#guard (MultiRoot.step Sparse.distinctCollection input) != input
#guard (input.eval database)[0] == [[1], [2]] == [[1], [2]]
#guard (input.eval database)[1] == [[.number 1], [.null], [.number 1], [.number 2]]
#guard (input.eval database)[2] == [[.number 1], [.null], [.number 1], [.number 2]]
#guard (input.eval database)[3] == [[.number 1], [.null], [.number 1], [.number 2]]
#guard (input.eval database)[1].length == 4
#guard (input.eval database)[2].length == 4
#guard (input.eval database)[3].length == 4

def evidence : Evidence :=
  ⟨"graph.collect-distinct", ``Sparse.distinctCollection, ``sound, ``Optimizer.optimize, ``regression,
   "Collect-distinct pushdown for a doubled union over a distinct UNWIND of a shared collection, with repeated roots, NULL filtering, duplicate rows, and concrete optimizer strategies"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.GraphCollectDistinct
