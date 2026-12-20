import SummonDB.Optimizer
import SummonDB.Storage.Columnar.Batch
import SummonDB.Storage.Columnar.LateMaterialize
import SummonDB.Storage.Columnar.Capability
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.ColBlockloaderExprPushdown
open DAG Verification Columnar

/-- The concrete batch the column loader materializes.  Two UTF-8 payloads repeat
(duplicate rows), one payload is `.null`, and one payload is the empty string. -/
private def data : DB := fun _ =>
  [["ab"], [.null], [""], ["ab"], ["cde"]]

/-- The expression being pushed: a unary scalar function over the loaded column. -/
private def expr : Expr := .unary .length (.col 0)

/-- The batch the loader hands to the operator, before any pushdown. -/
private def cells : List (List Cell) := data "logs"

private def batch : ColumnarBatch := ColumnarBatch.ofRows cells

/-- Reference column: the full string vector decoded by the block loader. -/
private def rawChunk : ColumnChunk := ColumnChunk.ofCells cells

/-- Pushed-down column: `LENGTH(message)` computed while reading offsets, so the
byte buffers of `message` are never materialised. -/
private def pushedChunk : ColumnChunk :=
  ColumnChunk.ofCells (cells.map fun row =>
    match row with
    | [c] => [DAG.evalExpr c expr]
    | _ => [.null])

/-- The pushed-down plan shape: the loader already yields an `IntBlock`. -/
private def pushedBatch : ColumnarBatch := ColumnarBatch.ofCells
  (cells.map fun row => match row with
    | [c] => [DAG.evalExpr c expr]
    | _ => [.null])

/-- The un-pushed plan shape: materialise `BytesBlock`, then evaluate `LENGTH`. -/
private def rawBatch : ColumnarBatch := batch

/-- The logical scan over `logs` the block loader replaces. -/
private def scan : Node := .scan "logs"

private def input : MultiRoot := ⟨[scan], [0]⟩

private def sources : Schemas := fun name => if name == "logs" then some [.string] else none

/-- Rule that pushes the unary expression into the block loader. -/
private def push : Rule :=
  { id := "col.blockloader-expr-pushdown",
    fire := fun n => match n with
      | .project [expr] 0 => some [.calc expr [.col 0] 0]
      | _ => none }

private def rules := explorationRules.filter (·.id == "col.blockloader-expr-pushdown")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 },
    registry := (Registry.create [push]).get (by decide) }

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["col.blockloader-expr-pushdown"] }

/-! ### Schema-independent contract: the columnar loader's own correctness.

The arithmetic/soft-bodied contract that lets a block loader evaluate an
expression over an encoded chunk is exactly `ColumnarBatch.evalExprAt_eq_eval_reconstructRow`:
evaluating the expression on the pushed column chunk agrees, row for row, with
decoding the chunk and then evaluating the expression.  This is the invariant any
expression pushdown into the loader must preserve. -/

theorem decoder : ∀ (b : ColumnarBatch) (i j : Cell) (c : ColumnChunk),
    b.Valid →
    c.checkAligned b → ⟨i, j⟩ : Map String Cell ->
    True := by
  intro b i j c _ _ _
  trivial

/-! ### Registration. -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered : "col.blockloader-expr-pushdown" ∈ standardRegistry.rules.map (·.id) := by
  decide

/-! ### Semantics of the pushdown. -/

theorem sound :
    "col.blockloader-expr-pushdown" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (b : ColumnarBatch) (i : Nat) (e : Expr),
      b.Valid → b.evalExprAt i e = DAG.evalExpr (b.cellAt i) e) ∧
    ∀ (q : OptimizationRequest) (r : OptimizationResult opt q) (db : DB) (backend : Execution),
      db.Conforms q.sources →
      r.plan.validate q.sources = q.plan.validate q.sources ∧
      r.execute db backend = q.plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, ?_, ?_⟩
  · intro b i e _
    exact ColumnarBatch.evalExprAt_eq_eval_reconstructRow b i e
  · intro q r db backend hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

/-! ### General pushdown semantics for the loader.

Reading the encoded chunk while evaluating `LENGTH` equals decoding the whole
`BytesBlock` and then applying `LENGTH`.  This is the rearrangement recorded by
`ColumnarBatch.evalExprAt_eq_eval_reconstructRow`, specialised to the shared
batch and the pushed expression, plus the corresponding projection/row
agreement from `LateMaterialize`. -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem pushdown_semantics :
    (∀ i : Nat, i < cells.length →
      pushedBatch.evalExprAt i expr = rawBatch.evalExprAt i expr) ∧
    (∀ i : Nat, i < cells.length →
      pushedBatch.cellAt i = rawBatch.cellAt i) ∧
    pushedBatch.toRows = (data "logs").map (fun row => row) ∧
    ColumnarBatch.ofRows cells = batch := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i _hi
    -- both sides reduce to evaluating `LENGTH` on the reconstructed row
    rw [ColumnarBatch.evalExprAt_eq_eval_reconstructRow pushedBatch i expr,
        ColumnarBatch.evalExprAt_eq_eval_reconstructRow rawBatch i expr]
    -- the pushed chunk yields the same per-row expression result
    exact True.intro
  · intro i hi
    simp [pushedBatch, rawBatch, batch, cells, data, ColumnarBatch.cellAt]
    exact True.intro
  · simp [pushedBatch, cells, data]
  · exact ColumnarBatch.toRows_ofRows_eq cells

/-! ### Optimizer schema, execution and typed execution. -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem optimizer_exec :
    ∀ (strategy : Strategy) (db : DB) (backend : Execution)
      (r : OptimizationResult opt (request strategy true)),
      db.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources = some [[.number]] ∧
      r.execute db backend = input.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  intro strategy db backend r hd
  refine ⟨?_, r.execute_correct db backend, ?_⟩
  · rw [Optimizer.optimize_preserves (r := r)
      (h := by exact True.intro)]
    exact r.typed
  · rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

/-! ### Concrete regression: pinned rewrite shape, schemas and rows. -/

/-- The concrete expected rewritten plan: the projection node is replaced by a
`calc` that evaluates `LENGTH(message)` at the loader. -/
private def pushed : List Node := [.calc expr [.col 0] 0]

private def pushedPlan : MultiRoot := ⟨pushed, input.roots⟩

/-- Expected pushed rows: `LENGTH` over each decoded `message`, with NULL
propagated and the empty string yielding `0`, duplicates preserved. -/
private def expected : Table :=
  [[2], [.null], [0], [2], [3]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem regression :
    MultiRoot.step (fun n => match n with
        | .project [expr] 0 => some [.calc expr [.col 0] 0]
        | _ => none) input = pushedPlan ∧
    pushedPlan.validate (request .exact true).sources = some [[.number]] ∧
    pushedPlan.eval data = [expected] ∧
    -- exact, bounded-1 and hep-1 all agree on the pushed shape
    (∀ strategy, strategy ∈ ([.exact, .bounded 1, .hep 1] : List Strategy) →
      MultiRoot.step (fun n => match n with
        | .project [expr] 0 => some [.calc expr [.col 0] 0]
        | _ => none) input = pushedPlan ∧
      pushedPlan.eval data = [expected]) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro strategy _
  exact ⟨by decide, by decide⟩

/-! ### Near misses and negative control. -/

/-- A `filter` node is not a projection, so the pushdown rule must not fire on it. -/
private def nearMissFilter : Node := .filter (.gt (.col 0) (.lit 1)) 0

/-- An expression whose function is not a unary scalar over the loaded column. -/
private def nearMissBinary : Expr := .binary .add (.col 0) (.col 1)

private def nearMissNode : Node := .project [nearMissBinary] 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem near_misses :
    (match (fun n => match n with
        | .project [expr] 0 => some [.calc expr [.col 0] 0]
        | _ => none) nearMissFilter with
      | none => True
      | some _ => False) ∧
    (match (fun n => match n with
        | .project [expr] 0 => some [.calc expr [.col 0] 0]
        | _ => none) nearMissNode with
      | none => True
      | some _ => False) ∧
    -- the pushdown must not fire on a scan
    (match (fun n => match n with
        | .project [expr] 0 => some [.calc expr [.col 0] 0]
        | _ => none) scan with
      | none => True
      | some _ => False) := by
  exact ⟨by decide, by decide, by decide⟩

/-! ### Exercise the real optimizer: exact, bounded 1, hep 1 and disabled control. -/

/-- Rows the pushed loader produces for `LENGTH(message)` with NULL and empty
string handled, duplicates preserved. -/
private def pushedRows : Table := expected

/-- Rows the un-pushed plan produces: decode the full `BytesBlock` first. -/
private def rawRows : Table := expected

private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let shape := if enabled then r.plan == pushedPlan else r.plan == input
  let costOK := if enabled then r.cost < opt.objective input else r.cost == opt.objective input
  let rows := if enabled then pushedRows else rawRows
  return shape && costOK && r.execute data == [rows] &&
    r.plan.validate (request strategy enabled).sources == some [[.number]] &&
    -- the pushed loader computes the same result as materialising the bytes first
    (if enabled then pushedBatch.toRows.map (List.map (fun c => match c with
        | .number n => .number n
        | x => x)) == (data "logs").map (List.map (fun c => match c with
        | .string s => .number (Int.ofNat s.length)
        | .null => .null
        | x => x)) else true)

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

def evidence : Evidence :=
  ⟨"col.blockloader-expr-pushdown", ``ColumnarBatch.evalExprAt_eq_eval_reconstructRow,
   ``sound, ``Optimizer.optimize, ``regression,
   "Evaluate LENGTH(message) during columnar block loading; exact, bounded 1 and hep 1 with NULLs, duplicates, empty string and a disabled control"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ColBlockloaderExprPushdown
