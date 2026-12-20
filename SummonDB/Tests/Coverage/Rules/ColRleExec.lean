import SummonDB.Storage.Encoding.RLE
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.ColRleExec
open SummonDB.Storage Verification

/-!
## `col.rle-exec` — run-length and constant-block execution

`col.rle-exec` is **not** an optimizer rewrite rule: it is not registered in any
`Registry` and `RleColumn` never appears in `Node`/`MultiRoot` IR.  The topic is
implemented as the compressed-execution surface in
`SummonDB/Storage/Encoding/RLE.lean`:

* `RleColumn := List (Cell × Nat)` — a run carries its value *and* its length;
* `RleColumn.rleFilter` — the predicate is applied once per run header,
  never once per row (`rleFilter_expand`);
* `RleColumn.logicalLength` / `countNonNull` / `countNull` — folds over run
  lengths, i.e. `O(runs)` work for an `O(rows)` result (`logicalLength_eq`,
  `countNonNull_eq`, `countNull_eq`);
* `RleColumn.encode` — lossless run-length encoder (`encode_expand`).

Everything below is stated against `RleColumn.expand`, the flat vector one only
gets when one *does* materialize, so the guarantees pin exact expanded order and
multiplicity while the definitions charge work per run.

-- GAP: no optimizer rule, no IR node and no plan-level RLE execution exists for
this topic, so no `Evidence` entry with an `Optimizer.optimize` / registered-rule
integration is claimed here; only the real storage-level primitive is audited.
-/

/-! ### Fixtures: sorted low-cardinality column with a NULL/validity mask -/

private def runs : RleColumn :=
  [((.num 1), 3), (.null, 2), ((.num 5), 4), ((.num 7), 1)]

private def flatRows : List Cell :=
  [.num 1, .num 1, .num 1, .null, .null, .num 5, .num 5, .num 5, .num 5, .num 7]

private def empty : RleColumn := []

private def allNull : RleColumn := [(.null, 5)]

/-- Boundary: a zero-length run contributes no logical rows. -/
private def zeroRun : RleColumn := [((.num 5), 0), ((.num 2), 1)]

/-- `status = 200` from the topic's example, lifted to a cell predicate. -/
private def okStatus : Cell → Bool
  | .num 200 => true
  | _ => false

private def isFive : Cell → Bool
  | .num 5 => true
  | _ => false

/-- Distinct runs that happen to share a value are *not* merged by `rleFilter`,
and `encode` never merges across a non-adjacent gap. -/
private def twoHundred : RleColumn :=
  [((.num 200), 2), ((.num 404), 1), ((.num 200), 3), ((.num 200), 1)]

private def splitRuns : RleColumn :=
  [((.num 5), 1), ((.num 5), 2), ((.num 5), 3)]

/-! ### Near misses: empty, all-NULL, zero-length run, non-matching predicate -/

#guard (runs.rleFilter okStatus).isEmpty
#guard (runs.rleFilter (fun _ => true)) == runs
#guard (allNull.rleFilter isFive).isEmpty
#guard (empty.rleFilter okStatus).isEmpty
#guard (empty.countNonNull, empty.countNull) == (0, 0)
#guard (zeroRun.logicalLength, zeroRun.countNonNull, zeroRun.countNull) == (1, 1, 0)
#guard zeroRun.expand == [.num 2]
#guard (RleColumn.encode []).isEmpty
#guard (RleColumn.encode [.null, .null, .null]) == [((.null), 3)]

/-! ### Compressed filter: order and multiplicity preserved, runs kept symbolic -/

#guard twoHundred.rleFilter okStatus ==
  [((.num 200), 2), ((.num 200), 3), ((.num 200), 1)]
#guard (twoHundred.rleFilter okStatus).expand.length == 6
#guard (twoHundred.rleFilter okStatus).expand ==
  [.num 200, .num 200, .num 200, .num 200, .num 200, .num 200]
#guard (runs.rleFilter (fun c => c != .null)).length == 3          -- NULL run dropped
#guard (runs.rleFilter (fun c => c != .null)).countNonNull == 8

/-! ### Compressed aggregates fold run lengths, `O(runs)` for `O(rows)` results -/

#guard runs.logicalLength == 10
#guard flatRows.length == 10
#guard runs.countNonNull == 8
#guard runs.countNull == 2
#guard runs.countNonNull + runs.countNull == runs.logicalLength
#guard allNull.countNonNull == 0 && allNull.countNull == 5
#guard allNull.logicalLength == 5

/-! ### Encoder: lossless in, and does not merge across gaps; the seam merges -/

#guard RleColumn.encode flatRows == runs
#guard (RleColumn.encode flatRows).expand == flatRows
#guard (RleColumn.encode flatRows).length == 4
#guard (RleColumn.encode flatRows).length < flatRows.length
#guard RleColumn.encode splitRuns.expand == [((.num 5), 6)]
#guard RleColumn.encode flatRows.reverse ==
  [((.num 7), 1), ((.num 5), 4), (.null, 2), ((.num 1), 3)]
#guard RleColumn.encode (flatRows ++ flatRows) == runs ++ runs
#guard RleColumn.encode [.num 1, .num 1, .num 2, .num 1] ==
  [((.num 1), 2), ((.num 2), 1), ((.num 1), 1)]

/-! ### The production implementation of the topic, proved against flat semantics -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem sound :
    -- the compressed filter is a filter: expansion commutes with `filter`
    (∀ (f : Cell → Bool) (rs : RleColumn), (rs.rleFilter f).expand = rs.expand.filter f) ∧
    -- work is proportional to runs: filtering never lengthens the run list
    (∀ (f : Cell → Bool) (rs : RleColumn), (rs.rleFilter f).length ≤ rs.length) ∧
    -- the filter keeps a run header verbatim, so multiplicity is symbolic
    (∀ (f : Cell → Bool) (rs : RleColumn) (run : RleRun), run ∈ rs.rleFilter f → run ∈ rs) ∧
    -- logical length, non-NULL count and NULL count agree with the flat column
    (∀ (rs : RleColumn), rs.logicalLength = rs.expand.length) ∧
    (∀ (rs : RleColumn), rs.countNonNull = rs.expand.countP (· != .null)) ∧
    (∀ (rs : RleColumn), rs.countNull = rs.expand.countP (· == .null)) ∧
    -- the compressed aggregates partition the logical rows exactly
    (∀ (rs : RleColumn), rs.countNonNull + rs.countNull = rs.logicalLength) ∧
    -- encoding is lossless
    (∀ (cs : List Cell), (RleColumn.encode cs).expand = cs) := by
  refine ⟨fun f rs => RleColumn.rleFilter_expand f rs, ?_, ?_,
    fun rs => RleColumn.logicalLength_eq rs,
    fun rs => RleColumn.countNonNull_eq rs,
    fun rs => RleColumn.countNull_eq rs, ?_,
    fun cs => RleColumn.encode_expand cs⟩
  · intro f rs
    exact List.length_filter_le _ rs
  · intro f rs run hrun
    exact (List.mem_filter.mp hrun).1
  · intro rs
    rw [RleColumn.countNonNull_eq, RleColumn.countNull_eq, RleColumn.logicalLength_eq]
    have hpartition := List.length_eq_countP_add_countP (fun c : Cell => c == .null) (l := rs.expand)
    have hcompl : rs.expand.countP (· != .null) = rs.expand.countP (fun a => decide ¬(a == .null) = true) := by
      congr 1; funext c; change (!(c == .null)) = _; cases (c == .null) <;> rfl
    rw [hcompl, hpartition, Nat.add_comm]

/-! ### Independent concrete regression: pinned tables for runs, filters and counts -/

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem regression :
    -- the run list is kept symbolic: 4 headers, 10 logical rows
    runs.length = 4 ∧
    runs.logicalLength = 10 ∧
    runs.expand = flatRows ∧
    -- pinned filter shape: headers retained, non-adjacent duplicates not merged
    runs.rleFilter okStatus = [] ∧
    twoHundred.rleFilter okStatus = [((.num 200), 2), ((.num 200), 3), ((.num 200), 1)] ∧
    (twoHundred.rleFilter okStatus).expand =
      [.num 200, .num 200, .num 200, .num 200, .num 200, .num 200] ∧
    (runs.rleFilter (fun _ => true)) = runs ∧
    -- pinned aggregates over run lengths (no expansion)
    runs.countNonNull = 8 ∧
    runs.countNull = 2 ∧
    twoHundred.countNonNull = 7 ∧
    allNull.countNonNull = 0 ∧
    allNull.countNull = 5 ∧
    empty.logicalLength = 0 ∧
    -- pinned encoder output and its boundary behaviour
    RleColumn.encode flatRows = runs ∧
    RleColumn.encode splitRuns.expand = [((.num 5), 6)] ∧
    RleColumn.encode ([.num 1, .num 1, .num 2, .num 1]) =
      [((.num 1), 2), ((.num 2), 1), ((.num 1), 1)] := by decide +kernel

def evidence : Evidence :=
  ⟨"col.rle-exec", ``RleColumn.rleFilter, ``sound, ``RleColumn.logicalLength, ``regression,
   "RLE filter and count/aggregate fold evaluated once per run over sorted low-cardinality columns with NULLs, empty input, zero-length runs and non-adjacent duplicate runs"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ColRleExec
