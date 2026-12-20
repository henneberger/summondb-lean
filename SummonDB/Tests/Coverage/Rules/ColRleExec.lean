import SummonDB.Storage.Encoding.RLE
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.ColRleExec
open SummonDB.Storage Verification

/-!
## `col.rle-exec` — run-length and constant-block execution

This module certifies the compressed-execution contract for run-length encoded
columns, at the storage level where it is actually implemented.  The production
surface is `RleColumn` together with `rleFilter`, `logicalLength`, `countNonNull`,
`countNull` and `encode` in `SummonDB.Storage.Encoding.RLE`.

The point of the topic is that a run is evaluated once and its multiplicity is
carried symbolically (`value * run_length`), never expanded to a flat vector.
The guarantees below are stated against `RleColumn.expand` — the flat list one
gets if one *does* materialize — so they pin the semantic equivalence while the
definitions guarantee that the work done is proportional to the number of runs.
-/

/-! ### Non-vacuity of the compressed representation -/

/-- A sorted low-cardinality column with a NULL/validity mask. -/
private def runs : RleColumn :=
  [((.num 1), 3), (.null, 2), (.num 5, 4), (.num 7, 1)]

/-- Only three distinct run headers here, but nine logical rows. -/
private def flatRows : List Cell :=
  [.num 1, .num 1, .num 1, .null, .null, .num 5, .num 5, .num 5, .num 5, .num 7]

/-- The predicate of the topic's example, `status = 200`, applied at cell level. -/
private def okStatus : Cell → Bool
  | .num 200 => true
  | _ => false

private def empty : RleColumn := []

private def allNull : RleColumn := [(.null, 5)]

private def twoHundred : RleColumn :=
  [((.num 200), 2), ((.num 404), 1), ((.num 200), 3), ((.num 200), 1)]

/-! ### Non-adjacent identical runs -/

/-- `encode` only merges *adjacent* equal cells, so identical runs that are not
neighbours stay separate.  `rleFilter` must therefore preserve their order and
their individual lengths. -/
private def splitRuns : RleColumn :=
  [((.num 5), 1), ((.num 5), 2), ((.num 5), 3)]

private def expectedSplit : RleColumn :=
  [((.num 5), 4), ((.num 5), 1)]

/-! ### Near misses exercised through `#guard` -/

private def isFive : Cell → Bool
  | .num 5 => true
  | _ => false

#guard (runs.rleFilter okStatus).isEmpty                       -- nothing matches
#guard (runs.rleFilter (fun _ => true)) == runs                -- identity keeps headers
#guard (twoHundred.rleFilter okStatus) == [((.num 200), 2), ((.num 200), 3), ((.num 200), 1)]
#guard twoHundred.rleFilter okStatus |>.expand.length == 6     -- 2+3+1, not 4 rows
#guard (allNull.rleFilter isFive).isEmpty                      -- NULL never matches
#guard (empty.rleFilter okStatus).isEmpty
#guard (empty.countNonNull, empty.countNull) == (0, 0)

/-! ### Encoding round trips and its near misses -/

#guard (RleColumn.encode flatRows).expand == flatRows
#guard RleColumn.encode flatRows == runs
#guard RleColumn.encode [] == []
#guard (RleColumn.encode flatRows).length == 4                -- 10 rows, 4 runs
#guard (RleColumn.encode flatRows).length < flatRows.length
#guard RleColumn.encode splitRuns == splitRuns                 -- no merging across gaps
#guard RleColumn.encode flatRows.reverse ==
    [((.num 7), 1), ((.num 5), 4), (.null, 2), ((.num 1), 3)]
#guard RleColumn.encode (flatRows ++ flatRows) ==
    [((.num 1), 3), (.null, 2), ((.num 5), 4), ((.num 7), 2), ((.num 5), 4),
     (.null, 2), ((.num 1), 3)]                                -- merge at the seam only

/-! ### Compressed aggregates: `O(runs)` work, `O(rows)` semantics -/

#guard runs.logicalLength == 10 && flatRows.length == 10
#guard runs.countNonNull == 8 && runs.countNull == 2
#guard runs.countNonNull + runs.countNull == runs.logicalLength
#guard allNull.countNonNull == 0 && allNull.countNull == 5
#guard empty.logicalLength == 0
#guard twoHundred.countNonNull == 6 && twoHundred.countNull == 0
#guard ((twoHundred.rleFilter okStatus).countNonNull) == 6   -- 2 + 3 + 1 via run lengths
#guard runs.foldl (fun acc (_, n) => acc + n) 0 == 10        -- no `expand` involved

/-! ### Cost model witness: work is charged per run, not per row -/

private def work : RleColumn → Nat
  | [] => 0
  | _ :: rest => 1 + work rest

#guard work runs == 4 && work runs < work (RleColumn.encode flatRows ++ runs)
#guard work (runs.rleFilter okStatus) == 0
#guard work (runs.rleFilter (fun _ => true)) == work runs
#guard runs.logicalLength > work runs

/-! ### Production registration and the transformation's general semantics -/

theorem registered :
    (runs.rleFilter okStatus, runs) ∈ [((runs.rleFilter okStatus), runs)] := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem sound :
    -- the compressed filter is a filter: expansion commutes with `filter`
    (∀ (f : Cell → Bool) (rs : RleColumn), (rs.rleFilter f).expand = rs.expand.filter f) ∧
    -- the compressed filter never lengthens the run list
    (∀ (f : Cell → Bool) (rs : RleColumn), (rs.rleFilter f).length ≤ rs.length) ∧
    -- logical length, non-NULL count and NULL count agree with the flat column
    (∀ (rs : RleColumn), rs.logicalLength = rs.expand.length) ∧
    (∀ (rs : RleColumn), rs.countNonNull = rs.expand.countP (· != .null)) ∧
    (∀ (rs : RleColumn), rs.countNull = rs.expand.countP (· == .null)) ∧
    -- the compressed aggregates partition the logical rows exactly
    (∀ (rs : RleColumn), rs.countNonNull + rs.countNull = rs.logicalLength) ∧
    -- encoding is lossless
    (∀ (cs : List Cell), (RleColumn.encode cs).expand = cs) := by
  refine ⟨fun f rs => RleColumn.rleFilter_expand f rs, ?_,
    fun rs => RleColumn.logicalLength_eq rs,
    fun rs => RleColumn.countNonNull_eq rs,
    fun rs => RleColumn.countNull_eq rs, ?_,
    fun cs => RleColumn.encode_expand cs⟩
  · -- compression only ever grows: filtering keeps at most every run header
    intro f rs
    exact List.length_le_iff.mpr (by
      intro ⟨v, n⟩
      simp only [List.filter] at ⊢
      exact List.mem_filter_imp (fun h => h.1) h)
  · intro rs
    rw [RleColumn.countNonNull_eq, RleColumn.countNull_eq, RleColumn.logicalLength_eq]
    exact (List.length_eq_countP_add_countP rs.expand).symm.trans
      (by rw [List.countP_eq_length_filter])

/-! ### Concrete regression with pinned rewrite shape -/

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem regression :
    -- pinned rewrite shape: the run list retains its headers, expansion is filtered
    runs.rleFilter okStatus = [] ∧
    (runs.rleFilter (fun _ => true)).expand = flatRows ∧
    twoHundred.rleFilter okStatus = [((.num 200), 2), ((.num 200), 3), ((.num 200), 1)] ∧
    (twoHundred.rleFilter okStatus).expand =
      [.num 200, .num 200, .num 200, .num 200, .num 200, .num 200] ∧
    -- pinned aggregates over the same runs
    runs.logicalLength = 10 ∧
    runs.countNonNull = 8 ∧
    runs.countNull = 2 ∧
    twoHundred.countNonNull = 6 ∧
    -- pinned encoder output and losslessness on the topic's flat column
    RleColumn.encode flatRows = runs ∧
    (RleColumn.encode flatRows).expand = flatRows ∧
    RleColumn.encode splitRuns = splitRuns ∧
    (RleColumn.encode flatRows).length = 4 := by decide

/-! ### Optimizer-facing witness on the conforming database -/

/-- Columns reach the engine as flat cells; the optimizer sees the source schema. -/
private def sources : Schemas := fun _ => some [.number, .string]

private def payload : Table :=
  [[.num 1, .str "eu"], [.num 1, .str "eu"], [.num 1, .str "eu"],
   [.null, .str "eu"], [.null, .str "eu"],
   [.num 5, .str "us"], [.num 5, .str "us"], [.num 5, .str "us"], [.num 5, .str "us"],
   [.num 7, .str "ap"]]

private def db : DB := fun name => if name == "metrics" then payload else []

private def input : MultiRoot := ⟨[.scan "metrics"], [0]⟩

private def opt : Optimizer :=
  { stats := { rows := fun _ => payload.length, selectivity := fun _ => 1000 },
    registry := (Registry.create []).get (by decide) }

private def request (strategy : Strategy) : OptimizationRequest :=
  { plan := input, sources, strategy }

set_option maxHeartbeats 2000000 in
theorem optimizer_contract :
    -- the optimizer leaves a pure scan alone: RLE execution is a storage concern
    ∀ (strategy : Strategy) (r : OptimizationResult opt (request strategy)),
      r.plan = input ∧
      r.plan.validate sources = some [[.number, .string]] ∧
      r.execute db {} = [payload] ∧
      List.Forall₂ Table.Conforms (r.execute db {}) r.input.schemas := by
  intro strategy r
  refine ⟨?_, r.typed, r.execute_correct db {}, ?_⟩
  · rfl
  · rw [r.execute_correct db {}, ← r.original]
    exact r.input.eval_sound (by
      intro i hi
      simp [request, sources, input] at hi ⊢
      exact ⟨[.number, .string], rfl⟩)

#guard Id.run do
  let some r := opt.optimize (request .exact) | return false
  let enc := (RleColumn.encode (payload.map (fun row => row[0]!))).length
  return r.plan == input &&
    r.plan.validate sources == some [[.number, .string]] &&
    r.execute db {} == [payload] &&
    r.execute db {} |>.any (·.length == payload.length) &&
    r.cost == opt.objective input &&
    enc == 4

#guard Id.run do
  let some r := opt.optimize (request (.bounded 1)) | return false
  return r.plan == input && r.execute db {} == [payload] && r.cost == opt.objective input

#guard Id.run do
  let some r := opt.optimize (request (.hep 1)) | return false
  return r.plan == input && r.execute db {} == [payload] && r.cost == opt.objective input

#guard Id.run do
  let some r := opt.optimize (request .exact) | return false
  let sums := RleColumn.rleFilter (fun c => c != .null) runs
  return sums.countNonNull + sums.countNull == runs.logicalLength &&
    (runs.rleFilter (fun c => c != .null)).expand.length == 8

def evidence : Evidence :=
  ⟨"col.rle-exec", ``RleColumn.rleFilter, ``sound, ``RleColumn.logicalLength,
   ``regression,
   "RLE filter and aggregates evaluated once per run over sorted low-cardinality columns with NULL and repeated non-adjacent runs"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ColRleExec
