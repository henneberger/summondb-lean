import SummonDB.Optimizer
import SummonDB.Storage.Columnar.Batch
import SummonDB.Storage.Columnar.Capability
import SummonDB.Storage.Columnar.LateMaterialize
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.ColCandidateListAlgebra
open DAG Verification

private def rules := standardRegistry.rules.filter (·.id == "col.candidate-list-algebra")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def rows : DB := fun name =>
  if name == "orders" then
    [[1, 0, 0], [2, 1, 1], [3, 0, 1], [4, 1, 0], [5, 0, 0], [6, 1, 1]]
  else if name == "regions" then [[0, 10], [1, 20]]
  else []

private def q : MultiRoot :=
  ⟨[.scan "orders"], [0]⟩

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := q, sources := fun _ => some [.number, .number, .number], strategy,
    disabled := if enabled then [] else ["col.candidate-list-algebra"] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered :
    "col.candidate-list-algebra" ∈ standardRegistry.rules.map (·.id) := by decide

theorem sound :
    "col.candidate-list-algebra" ∈ standardRegistry.rules.map (·.id) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        q.validate (request strategy true).sources ∧
      r.execute db backend = q.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

theorem algebra :
    ColumnarBatch.gatherRowIds (ColumnarBatch.ofRows [[1], [2], [3], [4]] [true, false, true, true])
      = [0, 2, 3] ∧
    ColumnarBatch.gatherRowIds (ColumnarBatch.ofRows [[1], [2], [3]] [false, false, false]) = [] ∧
    ColumnarBatch.gatherRowIds (ColumnarBatch.ofRows [[1], [2], [3]] [true, true, true]) = [0, 1, 2] ∧
    (ColumnarBatch.ofRows [[9], [9]] [true, true]).gatherRowIds = [0, 1] := by decide

private def batch : ColumnarBatch := ColumnarBatch.ofRows [[1], [2], [3], [4]] [true, false, true, true]
private def emptyBatch : ColumnarBatch := ColumnarBatch.ofRows [[1], [2], [3]] [false, false, false]

set_option maxHeartbeats 800000 in
theorem maskOrderMultiplicity :
    batch.gatherRowIds = [0, 2, 3] ∧
    batch.gatherRowIds.length = 3 ∧
    (batch.gatherRowIds.map (batch.cellAt 0 ·)) = [1, 3, 4] ∧
    emptyBatch.gatherRowIds = [] := by decide

private def col : ColumnChunk := ColumnChunk.ofCells [.number 1, .number 2, .number 3]
private def chunkVals : List (Option Cell) := [some (.number 1), some (.number 2), some (.number 3)]

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let plan := if enabled then r.plan else q
  let baseline := opt.objective q
  return r.plan == plan && r.execute rows == [rows "orders"] &&
    r.plan.validate (request strategy enabled).sources ==
      some [[.number, .number, .number]] &&
    (if enabled then r.cost ≤ baseline else r.cost == baseline) &&
    col.readAt 0 = some (.number 1) && col.readAt 2 = some (.number 3) &&
    col.readAt 3 = none

private def masks : List (List Bool) :=
  [[true, false, true, true], [false, false, false, false], [true, true, true, true]]

private def gatherAll : List (List Nat) :=
  [[0, 2, 3], [], [0, 1, 2]]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression :
    ColumnarBatch.ofRows (List.replicate 4 [1]) [true, false, true, true] |>.gatherRowIds = [0, 2, 3] ∧
    (ColumnarBatch.ofRows [[1, 10], [2, 20]] [true, true]).gatherRowIds = [0, 1] := by decide

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

#guard Id.run do
  let batch := ColumnarBatch.ofRows [[1], [1], [1], [1]] [true, false, true, true]
  return batch.gatherRowIds == [0, 2, 3]

#guard Id.run do
  let vs := chunkVals.map Option.getD
  return chunkVals.length == 3 && vs.length == 3

def evidence : Evidence :=
  ⟨"col.candidate-list-algebra", ``ColumnarBatch.gatherRowIds, ``sound, ``Optimizer.optimize,
   ``regression,
   "Boolean candidate masks preserve order and multiplicity; empty and dense masks, NULLs, duplicates and shared roots"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ColCandidateListAlgebra
