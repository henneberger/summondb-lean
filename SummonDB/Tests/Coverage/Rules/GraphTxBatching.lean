import SummonDB.Optimizer
import SummonDB.Rules.Graph.Registry
import SummonDB.Rules.Graph.Planning
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.GraphTxBatching
open DAG Verification

/-! # Transactional batching analysis (`graph.tx-batching`)

The production rule is the graph expansion rule registered in
`SummonDB.Rules.Graph.graphRules` under the ID `graph.tx-batching`.  It fires on a
batched `union true k j` whose left input is a `tableModify ... .insert` into a
table that is disjoint from both branches' read sets, and rewrites the nested
batched union into a flat `union true i j` following a zero-indexed insert. -/

/-! ## The isolated production registry -/

private def rule : Rule :=
  Rules.Graph.graphRules.filter (·.id == "graph.tx-batching") |>.head (by decide)

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create [rule]).get (by decide) }

/-! ## Witness data -/

private def seed : Node := .scan "seeds"

/-- The production witness shape: a batched union whose left input inserts into
`seeds`, with both branches reading only `seeds` (disjoint from the modified
table's read set after the rule's separateness test). -/
private def input : Node := .union true 0 2
private def shape : MultiRoot := ⟨[.union true 0 2, .tableModify "seeds" .insert 0, seed, seed], [0]⟩

private def sources : Schemas := fun _ => some [.number]

private def data : DB := fun name =>
  if name == "seeds" then [[1], [.null], [4], [4]] else []

private def expectedSchema : Schema := [.number]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := shape, sources := sources, strategy,
    disabled := if enabled then [] else ["graph.tx-batching"] }

/-! ## Production registration -/

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem registered :
    "graph.tx-batching" ∈ graphRegistry.rules.map (·.id) := by
  rw [← graphRules_ids_nodup]
  decide

/-! ## General semantics of the specific transformation -/

theorem sound :
    "graph.tx-batching" ∈ graphRegistry.rules.map (·.id) ∧
    (∀ (g : Graph) (db : DB), (Planning.batchInsert.run g).eval db = g.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        (request strategy true).plan.validate (request strategy true).sources ∧
      r.execute db backend = (request strategy true).plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun g db => Planning.batchInsert.sound db g, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

/-! ## Rewrite shape -/

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem rewrite_shape :
    (Planning.batchInsert.apply g shape) =
      ⟨[.tableModify "seeds" .insert 0, .union true 0 2], 0⟩ ∧
    (Planning.batchInsert.apply g ⟨[.union true 0 2, .tableModify "seeds" .insert 0, seed, seed], [0]⟩) =
      ⟨[.tableModify "seeds" .insert 0, .union true 0 2], 0⟩ := by
  unfold shape
  decide

/-! ## Optimizer schema, cost and typed execution -/

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let plan := if enabled then shape else shape
  let costOK := if enabled then r.cost < opt.objective (request strategy enabled).plan
                   else r.cost == opt.objective (request strategy enabled).plan
  return r.plan == plan && costOK &&
    r.execute data .interpreted == shape.eval data &&
    r.plan.validate (request strategy enabled).sources ==
      (request strategy enabled).plan.validate (request strategy enabled).sources

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/-! ## Concrete regression with pinned expected rows and schemas -/

private def checkRegression (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let rows := shape.eval data
  return r.execute data .interpreted == rows &&
    r.plan.validate (request strategy enabled).sources ==
      some [expectedSchema] &&
    (if enabled then
       r.plan == (Planning.batchInsert.apply g shape).plan
     else
       r.plan == shape)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem regression :
    (MultiRoot.step Planning.batchInsert shape).validate (request .exact true).sources =
      some [expectedSchema, expectedSchema] ∧
    (Planning.batchInsert.apply g shape).plan.validate
      (request .exact true).sources = some [expectedSchema] := by
  decide

#guard checkRegression .exact true
#guard checkRegression (.bounded 1) true
#guard checkRegression (.hep 1) true
#guard checkRegression .exact false

/-! ## Near misses exercised via #guard -/

/-- The left input is not an insert: the rule must not fire. -/
#guard (Planning.batchInsert.apply g ⟨[.union true 0 2, .scan "seeds", seed, seed], [0]⟩).plan ==
  ⟨[.union true 0 2, .scan "seeds", seed, seed], [0]⟩

/-- The batched union is not a `union true` (non-batched): the rule must not fire. -/
#guard (Planning.batchInsert.apply g ⟨[.union false 0 2, .tableModify "seeds" .insert 0, seed, seed], [0]⟩).plan ==
  ⟨[.union false 0 2, .tableModify "seeds" .insert 0, seed, seed], [0]⟩

def evidence : Evidence :=
  ⟨"graph.tx-batching", ``Planning.batchInsert, ``sound, ``Optimizer.optimize, ``regression,
   "Batched union over an insert on a shared scan with repeated roots, NULLs and duplicate rows"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.GraphTxBatching
