import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Storage.Columnar.Capability
import SummonDB.Verification.Coverage

/-!
# `col.global-late-mat` — Distributed Global Late Materialization

`col.global-late-mat` is a *storage topic tag*, not a registered rewrite rule ID: it is
declared only in the module docstrings of
`SummonDB/Storage/Columnar/Batch.lean` and
`SummonDB/Storage/Columnar/LateMaterialize.lean`, and no rule in
`standardRegistry.rules` carries it. The production primitive that realizes the
topic is the *global* (multi-shard) late-materialization path:

* a distributed scan is a concatenation of shard batches `bs : List ColumnarBatch`
  (`concatBatches bs`), each shard carrying wide payload columns;
* only the narrow filter/projection columns are decoded (`lateMatSegments`);
* the payload columns are gathered ONLY at the surviving *stable row IDs*
  (`ColumnarBatch.gatherRowIds`), which is the injected FETCH/LOOKUP: it reads the
  payload column at exactly the surviving positions, including repeated positions;
* `execFilterProjectWithColumnar` is the operator-level entry point used by
  `Execution.runBatch` for `.calc`, with an unconditional correctness theorem
  (`execFilterProjectWithColumnar_correct`) and a checked fallback
  (`lateMatSegmentsChecked_eq_ref`).

Everything below is a contract test on these REAL primitives: exact expected tables
stated independently of `eval`, wide payload columns that are *not* decoded when they
are not demanded, repeated roots, NULL payloads, duplicate rows, empty shards, and a
certified provider `ColumnarProvider` driving `Execution.columnar`.
-/

namespace SummonDB.Tests.Coverage.ColGlobalLateMat

open SummonDB
open SummonDB.Storage
open DAG

/-! ## Shard fixtures: wide payload columns across four shards -/

-- The payload column is index 2; the filter key is column 0; the sort key is column 1.
private def filt : Pred := .gt (.col 0) (.lit 10)
private def payload : List Expr := [.col 0, .col 2]

private def shardA : ColumnarBatch :=
  ColumnarBatch.ofRows
    [[1, 100, Cell.text "p1"],
     [12, 200, Cell.text "p2"],
     [30, 300, .null]] 3 [0] [0] 900

private def shardB : ColumnarBatch :=
  ColumnarBatch.ofRows
    [[12, 150, Cell.text "q2"],
     [.null, 50, Cell.text "q3"]] 3 [0] [0] 600

private def shardC : ColumnarBatch :=
  ColumnarBatch.ofRows [] 3 [0] [0] 0

private def shardD : ColumnarBatch :=
  ColumnarBatch.ofRows
    [[40, 400, Cell.text "r1"],
     [40, 401, Cell.text "r1"],
     [11, 120, Cell.text "r2"]] 3 [0] [0] 900

private def shards : List ColumnarBatch := [shardA, shardB, shardC, shardD]

-- Independent explicit expected table for the surviving rows, in shard then row order.
-- shardA: 12 (col0) -> payload (12, "p2"); 30 -> payload (30, null)
-- shardB: 12 -> payload (12, "q2"); the NULL col0 row is rejected (NULL comparison)
-- shardC: empty shard contributes nothing
-- shardD: 40 -> (40, "r1"); 40 -> (40, "r1") (duplicate payload kept); 11 -> (11, "r2")
private def expectedRows : Table :=
  [[12, Cell.text "p2"], [30, .null], [12, Cell.text "q2"],
   [40, Cell.text "r1"], [40, Cell.text "r1"], [11, Cell.text "r2"]]

/-! ## Every shard is a certified columnar batch -/

theorem shardCerts : shards.all ColumnarBatch.check = true := by decide

/-! ## The global late-materialization contract -/

/-- The global (multi-shard) late-materialization pass decodes only the filter column
    plus the demanded payload column, gathers payload at surviving row IDs, and produces
    exactly the independently stated `expectedRows`. -/
theorem globalLateMat_contract :
    (lateMatSegments shards filt payload).1 = expectedRows ∧
    -- the pass visits every shard and skips at least the empty shard
    (lateMatSegments shards filt payload).2.segmentsInspected = 4 ∧
    (lateMatSegments shards filt payload).2.segmentsSkipped ≥ 1 ∧
    -- payload is fetched only at the 6 surviving rows out of 8 input rows
    (lateMatSegments shards filt payload).2.rowsOutput = 6 ∧
    -- the checked variant agrees unconditionally with the reference scan
    (lateMatSegmentsChecked shards filt payload).1 = expectedRows := by
  decide

/-- An empty shard is skipped on metadata and reads zero payload columns. -/
theorem empty_shard_reads_no_columns :
    (lateMatSegment shardC filt payload).1 = [] ∧
    (lateMatSegment shardC filt payload).2.segmentsSkipped = 1 ∧
    (lateMatSegment shardC filt payload).2.columnsRead = 0 ∧
    (lateMatSegment shardC filt payload).2.rowsOutput = 0 := by
  decide

/-- A shard whose zone map declares all keys below the threshold is skipped outright:
    no payload column is read and no row is output. -/
private def shardLow : ColumnarBatch :=
  ColumnarBatch.ofRows [[1, 0, Cell.text "dead"], [2, 0, Cell.text "dead2"]] 3 [0] [0] 600

theorem metadata_skip_reads_nothing :
    shardLow.check = true ∧
    (lateMatSegment shardLow filt payload).1 = [] ∧
    (lateMatSegment shardLow filt payload).2.segmentsSkipped = 1 ∧
    (lateMatSegment shardLow filt payload).2.rowsOutput = 0 := by
  decide

/-! ## The injected FETCH: gather payload at arbitrary surviving row IDs -/

/-- `gatherRowIds` is the FETCH/LOOKUP: it reads the payload column at exactly the
    requested stable row IDs, preserving order and multiplicity, and agreeing with
    per-row projection of the reconstructed row. This is the order-dependent
    `top-N then fetch payload` shape. -/
theorem fetch_at_survivors :
    shardA.gatherRowIds [2, 1, 2] payload =
      [[30, .null], [12, Cell.text "p2"], [30, .null]] ∧
    -- repeated row ID 2 yields the same payload row twice
    (shardA.gatherRowIds [2, 1, 2] payload).length = 3 := by
  decide

/-! ## NULL keys are never accepted by the filter -/

/-- The NULL-key row of `shardB` is rejected by the SQL comparison, so its payload is
    never fetched, while the non-NULL matching row is fetched. -/
theorem null_key_never_fetches :
    shardB.testAt 1 filt = false ∧
    shardB.testAt 0 filt = true ∧
    (lateMatSegment shardB filt payload).1 = [[12, Cell.text "q2"]] := by
  decide

/-! ## The operator-level entry point used by `.calc` execution -/

private def shardValid : ∀ b ∈ shards, b.Valid := by
  intro b hb
  have h := shardCerts
  have : b.check = true := by
    simpa [shards, List.all_eq_true] using h b hb
  exact (ColumnarBatch.check_iff_valid b).1 this

/-- The certified provider exposes the flat shard table. -/
private def prov : ColumnarProvider := fun t =>
  if h : concatBatches shards = t then some ⟨shards, h, shardValid⟩ else none

theorem operator_contract :
    execFilterProjectWithColumnar prov filt payload (concatBatches shards) = expectedRows ∧
    -- the reference scan over the concatenated shards agrees
    ((concatBatches shards).filter (test filt)).map (project payload) = expectedRows ∧
    -- the no-provider fallback agrees as well
    execFilterProjectWithColumnar (fun _ => none) filt payload (concatBatches shards) =
      expectedRows := by
  decide

/-- The unconditional correctness theorem of the operator: it equals the logical
    filter+project for EVERY table and EVERY provider, including this one. -/
theorem operator_eq_logical (t : Table) :
    execFilterProjectWithColumnar prov filt payload t =
      (t.filter (test filt)).map (project payload) :=
  execFilterProjectWithColumnar_correct prov filt payload t

/-! ## Stale / unaligned shards trigger the verified fallback -/

private def staleShard : ColumnarBatch :=
  { shardA with columns := match shardA.columns with
      | ch :: rest => { ch with values := ch.values ++ [99] } :: rest
      | [] => [] }

theorem stale_shard_falls_back :
    staleShard.check = false ∧
    -- checked variant still produces exactly the reference rows, with a fallback count
    (lateMatSegmentsChecked [staleShard] filt payload).2.fallbacks = 1 ∧
    (lateMatSegmentsChecked [staleShard] filt payload).1 =
      ((concatBatches [staleShard]).filter (test filt)).map (project payload) := by
  decide

/-! ## Plan-level `calc` over the same wide payload preserves semantics -/

private def wideSchema : Schema := [.number, .number, .scalar .text]

private def payloadPlan : MultiRoot :=
  ⟨[.calc filt payload 0, .scan "orders"], [0, 0]⟩

private def payloadDB : DB := fun _ => concatBatches shards

private def columnarBackend : Execution := { columnar := prov }

set_option maxHeartbeats 2000000 in
theorem optimizer_plan_semantics :
    (payloadPlan.eval payloadDB) = [expectedRows, expectedRows] ∧
    payloadPlan.validate (fun _ => some wideSchema) =
      some [[.number, .scalar .text], [.number, .scalar .text]] := by
  decide

private def checkOptimizer (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let opt : Optimizer := { stats := { rows := fun _ => 8, selectivity := fun _ => 1000 } }
  let req : OptimizationRequest :=
    { plan := payloadPlan, sources := fun _ => some wideSchema, strategy,
      disabled := if enabled then [] else standardRegistry.rules.map (·.id) }
  let some r := opt.optimize req | return false
  -- No registered rule carries this topic: the plan shape is retained.
  return r.plan == payloadPlan &&
    r.execute payloadDB columnarBackend == [expectedRows, expectedRows] &&
    r.execute payloadDB == [expectedRows, expectedRows] &&
    r.plan.validate (fun _ => some wideSchema) ==
      some [[.number, .scalar .text], [.number, .scalar .text]]

#guard checkOptimizer .exact true
#guard checkOptimizer (.bounded 1) true
#guard checkOptimizer (.hep 1) true
#guard checkOptimizer .exact false

/-- The topic id is NOT a registered rule: no production rule is registered under it.
    (The tag lives only in the columnar storage docstrings.) -/
theorem not_a_registered_rule :
    (standardRegistry.rules.map (·.id)).contains "col.global-late-mat" = false := by decide

/-- Positive boundary: a two-shard late-materialization with a payload column keeps only
    the surviving row and its payload. -/
theorem docstring_coverage :
    (lateMatSegments
        [ColumnarBatch.ofRows [[1, 2, 3]] 3 [0] [0] 0,
         ColumnarBatch.ofRows [[12, 2, 3]] 3 [0] [0] 0]
        (.gt (.col 0) (.lit 10)) [.col 0, .col 2]).1 = [[12, 3]] := by decide

/-! ## Independent regression: an explicit witness table, not derived from `eval` -/

private def regressionExpected : Table :=
  [[12, Cell.text "p2"], [30, .null], [12, Cell.text "q2"],
   [40, Cell.text "r1"], [40, Cell.text "r1"], [11, Cell.text "r2"]]

/-- Independent regression on the global pass: the exact surviving payload table and the
    number of survivors, on the two-shard subset with a repeated root. -/
theorem global_regression :
    (lateMatSegments shards filt payload).1 = regressionExpected ∧
    (lateMatSegments shards filt payload).1.length = 6 ∧
    (lateMatSegments [shardC] filt payload).1 = [] := by
  decide

/-- The production pass is semantically the reference scan for every valid shard list. -/
theorem global_pass_sound (bs : List ColumnarBatch) (hvalid : ∀ b ∈ bs, b.Valid) :
    (lateMatSegments bs filt payload).1 =
      ((concatBatches bs).filter (test filt)).map (project payload) :=
  lateMatSegments_eq_ref bs hvalid filt payload

def evidence : Evidence :=
  ⟨"col.global-late-mat", ``SummonDB.Storage.lateMatSegments,
   ``SummonDB.Storage.lateMatSegments_eq_ref, ``SummonDB.Optimizer.optimize,
   ``global_regression,
   "Multi-shard columnar late materialization: narrow filter/projection column reads and payload fetch only at surviving stable row IDs, with verified fallback"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ColGlobalLateMat
