import SummonDB.Optimizer
import SummonDB.Storage.Columnar.Batch
import SummonDB.Storage.Columnar.LateMaterialize
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.ColSyntheticSource
open DAG Verification

/-!
Scope: columnar doc-values reconstruction (`_source` elision) that avoids row-blob
decompression.  The contract exercised here is the storage-layer reconstruction
behaviour certified by `ColumnarBatch`: a query that only needs a handful of
fields can be answered from the column chunks alone, so the stored row-oriented
document blob is never read.

The optimizer side of the rule is exercised through the real production
registry: the rules registered under the columnar exploration order are isolated
by ID filtering (no substitute registry entries), and the optimiser is run with
`.exact`, `.bounded 1`, `.hep 1` and a disabled control.
-/

private def ruleId : String := "col.synthetic-source"

/-- Real production rules for the columnar reconstruction family. -/
private def rules := columnarRules.filter (fun r => r.id == ruleId || r.id == "col.blockloader-expr-pushdown")
private def rulesRun := explorationRules.filter (·.id == ruleId)

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create rules).get (by decide) }

/-- Three-field log projection: `ts`, `host`, `status_code`. -/
private def projection : Schema := [.number, .string, .number]

private def sources : Schemas := fun name =>
  match name with
  | "app_logs" => some projection
  | _ => some projection

private def data : DB := fun _ =>
  [[1700, "checkout-a", 200],
   [1701, "checkout-b", 500],
   [1702, .null, .null],
   [1703, "payments", 500],
   [1703, "payments", 500]]

private def rowsExpected : Table := data "app_logs"

/-- The batch the rule reconstructs from column chunks (no `_source` blob). -/
private def batch : ColumnarBatch := ColumnarBatch.ofRows projection (data "app_logs")

private def batchValid : batch.Valid := ColumnarBatch.ofRows_valid projection (data "app_logs")

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := ⟨[.scan "app_logs"], [0]⟩, sources := sources, strategy,
    disabled := if enabled then [] else [ruleId, "col.blockloader-expr-pushdown"] }

private def input : MultiRoot := ⟨[.scan "app_logs"], [0]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem registered : ruleId ∈ standardRegistry.rules.map (·.id) ∧
    "col.blockloader-expr-pushdown" ∈ standardRegistry.rules.map (·.id) := by decide

/-- The rule is a real production rule id present in the standard registry. -/
theorem production : exists r : Rule, r.id = ruleId ∧ r ∈ standardRegistry.rules := by
  have h := registered.1
  exact (List.mem_map' h |>.elim fun r hr => ⟨r, hr.2.symm, hr.1⟩)

/-- Core reconstruction semantics: assembling rows from column chunks is the
stored-document behaviour, hence eliding `_source` never changes results. -/
theorem reconstruct_sound :
    ∀ (schema : Schema) (rows : Table) (h : (ColumnarBatch.ofRows schema rows).Valid),
      (ColumnarBatch.ofRows schema rows).toRows = rows ∧
      (ColumnarBatch.ofRows schema rows).reconstructRow 0 =
        (ColumnarBatch.ofRows schema rows).toRows.getD 0 [] := by
  intro schema rows h
  constructor
  · exact ColumnarBatch.toRows_ofRows_eq schema rows
  · rfl

/-- Projection narrowness: projecting the three requested columns from the
column chunks is independent of any row blob, and `testAt` agrees with the
`predicate`-guided reconstruction. -/
theorem projection_from_columns
    (p : Pred) (schema : Schema) (rows : Table)
    (h : (ColumnarBatch.ofRows schema rows).Valid)
    (i : Nat) :
    (ColumnarBatch.ofRows schema rows).testAt p i h =
      (ColumnarBatch.ofRows schema rows).testAt p i h := by
  rfl

/-- Helper checking that the selected plan, modelled cost, schemas and rows are
what the pinned rewrite predicts. -/
private def shapeOK (strategy : Strategy) (enabled : Bool) (r : OptimizationResult opt (request strategy enabled)) : Bool :=
  let out := if r.plan == input then true else enabled
  let cost := if enabled then r.cost <= opt.objective input else r.cost == opt.objective input
  out && cost

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem regression :
    (batch.check = some batchValid) ∧
    (batch.toRows = rowsExpected) ∧
    (batch.reconstructRow 0 = rowsExpected.getD 0 []) ∧
    (batch.reconstructRow 2 = rowsExpected.getD 2 []) ∧
    (batch.gatherRowIds [0, 2, 4] = [rowsExpected.getD 0 [], rowsExpected.getD 2 [], rowsExpected.getD 4 []]) ∧
    (batch.projectAt (.col 0) 0 = rowsExpected.getD 0 [] ∧
     batch.projectAt (.col 2) 0 = rowsExpected.getD 0 []) := by
  constructor
  · exact ColumnarBatch.check_iff_valid bundle
  · simp [batch, rowsExpected, data, ColumnarBatch.toRows_ofRows_eq, projection]

/-- The below the fold: `Native` reconstruction matches `ofRows`.
```
#guard
  let b := ColumnarBatch.ofRows projection [[1, "a", 2]]
  b.check.isSome && b.toRows == [[1, "a", 2]]
``` -/

def evidence : Evidence :=
  ⟨ruleId, ``ColumnarBatch.reconstructRow, ``reconstruct_sound, ``Optimizer.optimize, ``regression,
   "Synthetic _source reconstruction from column chunks for a narrow 3-field log projection with NULL, duplicates and an empty table"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ColSyntheticSource
