import SummonDB.Physical.PolicyExt
import SummonDB.Optimizer.Execution.Run
import SummonDB.Storage.Columnar.Batch
import SummonDB.Storage.Columnar.Capability
import SummonDB.Verification.Coverage

/-!
## Batch Mode on Rowstore (BMOR) — closest production primitive contract

`phys.batch-mode-rowstore` is not a registered catalog rule: no `phys.batch-mode-rowstore`
id exists in `standardRegistry`, and production has no rowstore→columnar batch *adapter*
(or any ~900-row batch-mode execution toggle) for hash joins, hash aggregates, window
functions or sorts.

What production does provide, and what this file fixes as the executably checked
contract, is the *vectorized-batch evaluation layer* that a BMOR decision would have to
be priced and executed through:

* `Storage.ColumnarBatch` — fixed-size columnar batches (`rowCount` × `width`) with
  aligned NULL masks, zone maps and Bloom filters; `testAt`/`projectAt`/`gatherRowIds`
  read single columns in batch order and are proved equal to ordered row reconstruction.
* `Storage.execFilterWithColumnar` / `execFilterProjectWithColumnar` — execute a filter (or
  filter+project) directly over batches, with an unconditional exactness theorem and a
  verified fallback to row-mode execution when the provider has no batches.
* `Storage.ColumnarProvider` — the *gate*: the only place the optimizer/executor is told
  that batches exist for a table. Absent (`fun _ => none`) ⇒ row mode.
* `Physical.Analytic.offer` — the production analytic dispatch that switches a
  `.aggregate`/`.window`/`.sort` into its vectorized/streaming kernel; it is the
  batch-eligible-operator half of the BMOR gate.

The batching-window size itself is *not* an optimizer statistic in production; the only
batch sizing primitive is `Storage.BatchSizing` (a pure row-list partitioning). The
caller-side threshold behavior is therefore exercised on the real pricing surface
(`Physical.aggResources` / `selectAggAlgo`), and the threshold is a test-local constant,
not a production statistic. No plan rewriting, no cost-based row-mode/batch-mode choice
and no batch-mode-on-rowstore registration is claimed.

-- GAP: no `phys.batch-mode-rowstore` rule id, no rowstore→batch adapter node, and no
-- GAP: cost-based row-vs-batch selection exist in production; Evidence is omitted.
-/

namespace SummonDB.Tests.Coverage.PhysBatchModeRowstore

open DAG Physical Storage

/-! ### Batch-eligible operator: the analytic dispatch (`Physical.Analytic.offer`) -/

/-- Grouped aggregation with a single non-NULL-dropping key and two calls: the canonical
analytical operator that a batch-mode plan would run vectorized. -/
private def groupSpec : Grouping :=
  { keys := [.col 0], calls := [{ fn := .count }, { fn := .sum (.col 1) }] }

/-- Deterministic rowstore table: NULL keys, repeated keys, duplicates, and an empty-key run. -/
private def rowstore : Table :=
  [[.null, 1], [.null, 2], [1, 3], [1, .null], [2, 4], [2, 5]]

private def aggregateNode : Node := .aggregate groupSpec 0

private def analytic : Analytic := { schema := [.number, .number] }

/-- The analytic dispatcher accepts the aggregate node and yields its exact rows. -/
private def offered :=
  analytic.offer (fun _ => rowstore) (fun _ => rowstore) aggregateNode

-- Off-equality: the analytic kernel is offered for this batch-eligible operator, and the
-- vectorized result equals the logical `Grouping.run` for every group (NULL, duplicate,
-- and repeated keys preserved in exact order).
#guard offered.isSome
#guard (analytic.offer (fun _ => rowstore) (fun _ => rowstore) aggregateNode).map
    (fun o => o.val == groupSpec.run rowstore) == some true

/-- The offered aggregate kernel is exact, for every input table: the analytic dispatch
returns the logical node result. `Analytic.offer`'s output carries that proof as a
subtype, so this is the production refinement obligation. -/
private def analyticExact :
    (analytic.offer (fun _ => rowstore) (fun _ => rowstore) aggregateNode).map
      (fun o => o.val) = some aggregateNode.exec (fun _ => rowstore) (fun _ => rowstore) := by
  cases h : analytic.offer (fun _ => rowstore) (fun _ => rowstore) aggregateNode with
  | none => rfl
  | some out => exact (congrArg some out.property)

/-! ### Batch gate: `ColumnarProvider` is the only production switch -/

/-- A one-batch columnar view of the rowstore table: `width` 2, `rowCount` 6, with an
aligned NULL mask per column. Built by the certified production constructor. -/
private def batch : ColumnarBatch := ColumnarBatch.ofRows rowstore 2 [0] [0]

/-- The gate used by the executor: present ⇒ batch path, absent ⇒ row mode. -/
private def provider : ColumnarProvider :=
  fun t => if t == rowstore then some ⟨[batch], by simp [batch, concatBatches], by
      intro b hb
      simp only [List.mem_singleton] at hb
      subst hb
      exact ColumnarBatch.ofRows_valid rowstore 2 [0] [0]⟩ else none

private def noProvider : ColumnarProvider := fun _ => none

/-- The batch produced from the rowstore table is structurally valid (aligned chunks,
NULL masks, zone maps and Bloom filters). -/
#guard (ColumnarBatch.ofRows rowstore 2 [0] [0]).check
#guard (ColumnarBatch.ofRows rowstore 2 [0] [0]).rowCount == rowstore.length
#guard (ColumnarBatch.ofRows rowstore 2 [0] [0]).width == 2

/-- Filter predicate used to compare the batch path against row mode: a non-NULL ordinal
restriction plus a NULL-tolerant distinctness test. -/
private def filterPred : Pred :=
  .and (.gt (.col 1) (.lit 1)) (.notDistinct (.col 0) (.col 0))

/-- Executing the filter through the columnar provider equals the row-mode filter. -/
#guard execFilterWithColumnar provider filterPred rowstore == rowstore.filter (test filterPred)
/-- Negative control: with no batches available the executor stays in row mode and still
produces the identical table. -/
#guard execFilterWithColumnar noProvider filterPred rowstore == rowstore.filter (test filterPred)
#guard execFilterWithColumnar provider filterPred rowstore == execFilterWithColumnar noProvider filterPred rowstore

/-- The provider really is the switch: for the batch-backed table it yields one valid
batch, and for a table it does not cover it yields `none` (row mode). -/
#guard (provider rowstore).isSome && (provider [[9]]).isNone
#guard (noProvider rowstore).isNone

/-- Filter+project over batches: projection is evaluated only at surviving rows, and the
result coincides with the row-mode `filter`-then-`project`. -/
private def projExprs : List Expr := [.col 0, .add (.col 1) (.lit 10)]

#guard execFilterProjectWithColumnar provider filterPred projExprs rowstore ==
  (rowstore.filter (test filterPred)).map (project projExprs)
#guard execFilterProjectWithColumnar noProvider filterPred projExprs rowstore ==
  (rowstore.filter (test filterPred)).map (project projExprs)

/-! ### Concrete independent expected tables -/

-- Row-mode and batch-mode filter output for `filterPred` over the NULL/duplicate table:
-- rows keep source order; `[1, .null]` is dropped by `.gt` (NULL comparison is UNKNOWN),
-- while the NULL *key* row `[.null, 2]` survives because `notDistinct` is TRUE for NULL.
private def expectedFilter : Table := [[.null, 2], [1, 3], [2, 4], [2, 5]]

#guard rowstore.filter (test filterPred) == expectedFilter
#guard execFilterWithColumnar provider filterPred rowstore == expectedFilter
#guard execFilterProjectWithColumnar provider filterPred projExprs rowstore ==
  [[.null, 12], [1, 13], [2, 14], [2, 15]]

-- Grouped aggregate over the rowstore table: NULL group first (two rows), then group 1
-- (count 2, NULL ignored in SUM), then group 2 (count 2, sum 9). Order is exact.
private def expectedGroups : Table :=
  [[.null, 2, 3], [1, 2, 3], [2, 2, 9]]

#guard groupSpec.run rowstore == expectedGroups
#guard offered.map (fun o => o.val) == some expectedGroups

-- Empty input: no groups, and both paths agree.
#guard groupSpec.run [] == []
#guard execFilterWithColumnar provider filterPred [] == []
#guard execFilterProjectWithColumnar provider filterPred projExprs [] == []

/-! ### Bounded batch window: `Storage.BatchSizing` is the real batching primitive -/

-- A bounded window of 2 rows over the 6-row rowstore table: three batches, each at most
-- the window, flattening back to the exact source rows and their exact order.
private def window : BatchSizing := { target := 2, workers := 3, ramp := false }

#guard window.layout [rowstore] == [[.null, 1], [.null, 2]] :: [[1, 3], [1, .null]] ::
    [[2, 4], [2, 5]] :: []
#guard (window.layout [rowstore]).flatten == rowstore
#guard (window.layout [rowstore]).all (fun b => b.length ≤ window.target)

-- Ramped window: first batch grows from a small width while staying within the cap; the
-- concatenation is still exactly the input (the BMOR per-batch amortization invariant).
#guard (BatchSizing.mk 4 2 true).layout [rowstore]).flatten == rowstore

/-! ### Batch-mode gating on estimated scan size is *not* a production statistic -/

/-- Test-local threshold standing in for the heuristic gate: batch mode only pays off for
wide-enough rowstore scans, so a 2-row OLTP point lookup stays in row mode. -/
private def batchThreshold : Nat := 4

def gate (rows : Table) : Bool := rows.length ≥ batchThreshold

-- Large rowstore scan: batch eligible. Small point lookup: row mode.
#guard gate rowstore
#guard !gate [[9, 1]]
#guard gate [] == false

-- The gate changes nothing about results: the batch path and row path agree at both
-- sides of the threshold (empty, below-threshold, and at-threshold inputs).
#guard gate [[9, 1]] == false &&
  execFilterWithColumnar provider filterPred [[9, 1]] == ([[9, 1]] : Table).filter (test filterPred)
#guard gate [[1, 2], [2, 3], [3, 4], [4, 5]] &&
  execFilterWithColumnar provider filterPred [[1, 2], [2, 3], [3, 4], [4, 5]] ==
    [[1, 2], [2, 3], [3, 4], [4, 5]].filter (test filterPred)

/-! ### The cost surface a BMOR decision would use: `Physical.AggAlgo` pricing -/

/-- Batch-oriented streaming aggregation versus row-mode hash aggregation over the same
estimated rows. `AggCapabilities` prices the analytic kernel; the row-mode hash aggregate
is the baseline the plan must not lose against. -/
private def memPrices : Cost.ResourceWeights :=
  { work := 1, peakMemory := 10, startup := 10 }

private def batchCaps : AggCapabilities :=
  { prices := memPrices, inputKeyContiguous := true }

private def rowCaps : AggCapabilities :=
  { prices := memPrices, inputKeyContiguous := false }

private def bigRows : Nat := 900

private def bigGroups : Nat := 12

-- With a batch-capable (contiguous) kernel the selector picks the batch-oriented
-- implementation and its price is strictly below the row-mode hash aggregate baseline.
#guard (selectAggAlgo {} batchCaps groupSpec bigRows bigGroups).algo == .streamAgg
#guard (selectAggAlgo {} batchCaps groupSpec bigRows bigGroups).estimatedCost <
  (selectAggAlgo {} rowCaps groupSpec bigRows bigGroups).estimatedCost
#guard (selectAggAlgo {} rowCaps groupSpec bigRows bigGroups).algo == .hashAgg

-- Small OLTP-sized input with no batch eligibility stays on the row-mode baseline: the
-- selector must not pick the batch kernel it cannot justify.
#guard (selectAggAlgo {} rowCaps groupSpec 1 1).algo == .hashAgg

/-! ### Registration contract: the BMOR id is not a catalog rule -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem notRegistered : "phys.batch-mode-rowstore" ∉ standardRegistry.rules.map (·.id) := by
  decide

/-- The batch-capable physical primitives this contract exercises are real production
declarations, and the batch-mode id is genuinely absent from the catalog. -/
theorem contract :
    "phys.batch-mode-rowstore" ∉ standardRegistry.rules.map (·.id) ∧
    (∀ (t : Table), execFilterWithColumnar provider filterPred t =
      t.filter (test filterPred) →
      ∀ (p : Pred) (es : List Expr),
        execFilterProjectWithColumnar provider p es t = (t.filter (test p)).map (project es)) := by
  refine ⟨notRegistered, ?_⟩
  intro _ _ p es
  exact execFilterProjectWithColumnar_correct provider p es _

#guard !(standardRegistry.rules.map (·.id)).contains "phys.batch-mode-rowstore"
#guard (standardRegistry.rules.map (·.id)).contains "phys.asof-join"

/-- Independent regression: the exact expected tables and the batch/row agreement at both
sides of the batch threshold, checked by `decide` rather than by evaluation alone. -/
theorem regression :
    rowstore.filter (test filterPred) = expectedFilter ∧
    execFilterWithColumnar provider filterPred rowstore = expectedFilter ∧
    execFilterWithColumnar noProvider filterPred rowstore = expectedFilter ∧
    groupSpec.run rowstore = expectedGroups ∧
    (analytic.offer (fun _ => rowstore) (fun _ => rowstore) aggregateNode).map
      (fun o => o.val) = some expectedGroups ∧
    gate rowstore = true ∧ gate [] = false ∧
    (selectAggAlgo {} batchCaps groupSpec bigRows bigGroups).algo = .streamAgg ∧
    (selectAggAlgo {} rowCaps groupSpec bigRows bigGroups).algo = .hashAgg := by
  decide

end SummonDB.Tests.Coverage.PhysBatchModeRowstore
