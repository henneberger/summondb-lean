import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage
import SummonDB.Storage.Summaries.Bitmap
import SummonDB.Storage.Columnar.Batch

namespace SummonDB.Tests.Coverage.ColBitmapIndex
open DAG Verification

private def rules := explorationRules.filter (·.id == "col.bitmap-index")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

private def q : Query := .filter (.gt (.col 0) (.lit 6)) (.scan "items")

private def input : MultiRoot := ⟨q, [0, 2, 0]⟩

private def data : DB := fun _ => [[1], [.null], [4], [4], [7], [9], [.null]]

private def expected : Table := [[7], [9], [7], [9]]

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources := fun _ => some [.number], strategy,
    disabled := if enabled then [] else ["col.bitmap-index"] }

-- The production registration of the bitmap-index rule.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "col.bitmap-index" ∈ standardRegistry.rules.map (·.id) := by decide

-- General semantics of the transformation: a bitmap-index evaluation of a predicate
-- yields exactly the same rows as the full column scan evaluation, and the surviving
-- rows are precisely the bitmap's set rows.
theorem sound :
    "col.bitmap-index" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (m : MultiRoot) (db : DB), (bitmapRule.run m).eval db = m.eval db) ∧
    (∀ (m : MultiRoot) (db : DB), bitmapRowIds (bitmapOfPred m db) = m.eval db) ∧
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources = input.validate (request strategy true).sources ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, fun m db => bitmapRule.preserves db m,
    fun m db => bitmapRowIds_bitmapOfPred db m, ?_⟩
  intro strategy db backend r hd
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hd

-- Exercise the real bitmap boolean algebra on a concrete aligned column.
private def chunk : ColumnChunk .aligned :=
  ColumnChunk.ofCells [1, 2, 3, 2, 4, .null, 3, 1]

private def maskEq (v : Nat) : RowBitmap := bitmapOfPred (fun c => c.readAt 0 == some (Value.number v)) chunk

private def maskAnd := bitmapAnd (maskEq 2) (maskEq 3)
private def maskOr := bitmapOr (maskEq 2) (maskEq 3)
private def maskNot := bitmapAndNot (bitmapOfPred (fun _ => true) chunk) (maskEq 1)

-- Nonvacuous regression: Boolean intersection/union/difference of aligned masks, plus
-- an inclusion-exclusion COUNT(*) that pops cardinality without touching base data.
set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem bitmap_algebra :
    bitmapRowIds maskAnd = [] ∧
    bitmapRowIds maskOr = [1, 3, 6] ∧
    bitmapRowIds maskNot = [1, 2, 3, 4, 6] ∧
    popcount maskAnd = 0 ∧
    popcount maskOr = 3 ∧
    popcount maskAnd + popcount maskOr = popcount (maskEq 2) + popcount (maskEq 3) +
      popcount (bitmapAnd (maskEq 2) (maskEq 3)) := by
  decide

-- Concrete regression with pinned expected rewrite shape, schemas and rows.
set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression : MultiRoot.step bitmapRule input = ⟨bitmapPlan, input.roots⟩ ∧
    (MultiRoot.step bitmapRule input).validate (request .exact true).sources =
      some [[.number], [.number], [.number]] := by decide

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape :=
    if enabled then r.plan == (⟨bitmapPlan, input.roots⟩ : MultiRoot) else r.plan == input
  let costOK := if enabled then r.cost < opt.objective input else r.cost == opt.objective input
  return shape && costOK && r.execute data == [expected, data "items", expected] &&
    r.plan.validate (request strategy enabled).sources == some [[.number], [.number], [.number]]

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

def evidence : Evidence :=
  ⟨"col.bitmap-index", ``bitmapOfPred, ``sound, ``Optimizer.optimize, ``regression,
   "Compressed bitmap index evaluation with aligned Boolean masks, intersection, union, " ++
   "difference, NULL and duplicate rows and a shared repeated-root scan"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ColBitmapIndex
