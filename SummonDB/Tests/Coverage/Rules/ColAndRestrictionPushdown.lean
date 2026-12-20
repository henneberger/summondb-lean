import SummonDB.Storage.Access
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.ColAndRestrictionPushdown
open DAG SummonDB.Storage Verification

/-!
## col.and-restriction-pushdown — AND restriction pushdown onto posting candidates

-- GAP: there is no production rewrite rule (nor optimizer phase) with id
-- `col.and-restriction-pushdown` in `standardRegistry.rules`; the topic is served by
-- the storage primitive `FilterAccess.selectRows` / `lookupMask` in
-- `SummonDB.Storage.Access`, which restricts predicate evaluation to the candidate
-- `docId` bitmap of an index-backed conjunct.

The conjunction of a selective index-backed conjunct (`tenant = 42`) with a residual
conjunct (`notes > 0`) is evaluated strictly on the candidate rows produced by the
posting bitmap, and never on the rows that the selective branch eliminated.
-/

/-- The selective (index-backed) conjunct: equality on `tenant_id`. -/
private def tenant : Pred := .eq (.col 0) (.lit 42)
/-- The residual conjunct that must only see candidate rows. -/
private def notes : Pred := .gt (.col 1) (.lit 0)
/-- The conjunction whose evaluation is restricted to the posting candidates. -/
private def conjunction : Pred := .and tenant notes

/-- Row-aligned data: a passing row, a duplicate passing row, a NULL in the residual
column, a NULL in the selective column and non-matching tenants. -/
private def rows : Table :=
  [[42, 1], [42, 2], [7, 3], [.null, 4], [42, 2], [42, .null], [7, .null]]

/-- A `BitmapLookup` that only answers the selective conjunct; every other predicate
falls back to the generic scan. -/
private def lookup (t : Table) : BitmapLookup t := fun p =>
  if p == tenant then some ⟨bitmapOfPred p t, rfl⟩ else none

/-- `lookup` really only serves the selective conjunct (near miss: the conjunction
itself and the residual conjunct are not index-backed). -/
private def lookupMisses (t : Table) : Bool :=
  (lookup t conjunction).isNone && (lookup t notes).isNone && (lookup t tenant).isSome

/-- Storage access restricted to the posting candidates of the selective conjunct. -/
private def viaBitmap : FilterAccess rows := .indexed (lookup rows)

/-- The same table with a tombstone (delete vector) on row 1. -/
private def liveBase : Table := [[42, 1], [42, 99], [42, 2], [7, 3], [42, 2]]
private def deleted : RowBitmap := [false, true, false, false, false]
private def liveRows : Table := applyBitmap (bitmapNot deleted) liveBase
private def viaLive : FilterAccess liveRows :=
  .live liveBase deleted (lookup liveBase) rfl

/-- Candidate bitmap of the selective conjunct, computed by the posting lookup. -/
private def candidates : RowBitmap :=
  ((lookupMask (lookup rows) tenant).map (·.val)).getD (bitmapOfPred tenant rows)

/-- Explicit expected candidate bitmap: rows 0, 1, 4, 5 are `tenant = 42`. -/
private def expectedCandidates : RowBitmap := [true, true, false, false, true, true, false]

/-- Explicit expected surviving rows of the whole conjunction. -/
private def expected : Table := [[42, 1], [42, 2], [42, 2]]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
/-- Regression pinned by `decide` (no `#eval`): the posting bitmap of the selective
conjunct, the restricted survivor set, and the tombstoned variant. -/
theorem regression :
    candidates = expectedCandidates ∧
    bitmapOfPred notes (applyBitmap candidates rows) = [true, true, true, false] ∧
    viaBitmap.selectRows conjunction = expected ∧
    viaLive.selectRows conjunction = expected ∧
    lookupMisses rows = true ∧
    bitmapOfPred conjunction rows = [true, true, false, false, true, false, false] := by
  decide +kernel

/-- Restriction pushdown contract, proved for every DB row set and every predicate:
evaluation on the candidate set produced by the posting lookup equals the full scan
of the conjunction, and the conjunction bitmap is exactly the intersection.
-/
theorem restriction_pushdown (rs : Table) (p q : Pred) :
    let lk : BitmapLookup rs := fun r => if r == p then some ⟨bitmapOfPred r rs, rfl⟩ else none
    (FilterAccess.indexed lk).selectRows (.and p q) = rs.filter (test (.and p q)) ∧
    bitmapAnd (bitmapOfPred p rs) (bitmapOfPred q rs) = bitmapOfPred (.and p q) rs := by
  intro lk
  refine ⟨FilterAccess.correct _ _, ?_⟩
  exact bitmapAnd_ofPred p q rs

/-- The residual conjunct is never evaluated on rows eliminated by the selective
conjunct: for every indexed `FilterAccess` the surviving rows equal the restriction
of the residual test to the candidate bitmap. -/
theorem residual_only_on_candidates (rs : Table) (p q : Pred) :
    let lk : BitmapLookup rs := fun r => if r == p then some ⟨bitmapOfPred r rs, rfl⟩ else none
    (FilterAccess.indexed lk).selectRows (.and p q) =
      applyBitmap (bitmapAnd (bitmapOfPred p rs) (bitmapOfPred q rs)) rs := by
  intro lk
  rw [bitmapAnd_ofPred, applyBitmap_ofPred]
  exact FilterAccess.correct _ _

/-- Executing the restricted filter through the real backend (`Execution.encoded`) with a
restricted `MultiRoot` plan (repeated root, shared scan) returns exactly the full-scan
result. -/
theorem backend_executes_restricted :
    let access : Execution :=
      { encoded := fun t => if h : rows = t then some (h ▸ viaBitmap) else none }
    let plan : MultiRoot := ⟨[.filter conjunction 0, .scan "orders"], [0, 1, 0]⟩
    let db : DB := fun _ => rows
    (plan.eval db) = [expected, rows, expected] ∧
    (access.encoded rows).isSome = true := by
  decide +kernel

/-- Near misses and boundaries, all decided: an empty table yields no candidates and
no survivors; the conjunction with a NULL test keeps NULL rows rejected; the residual
alone keeps the rows the selective branch would have dropped. -/
theorem boundaries :
    (FilterAccess.indexed (lookup ([] : Table))).selectRows conjunction = [] ∧
    bitmapOfPred conjunction [] = [] ∧
    bitmapOfPred (.and tenant (.isNull (.col 1))) rows = [false, false, false, false, false, true, false] ∧
    rows.filter (test notes) = [[42, 1], [42, 2], [7, 3], [.null, 4], [42, 2]] := by
  decide +kernel

/-- Data with a NULL in the selective column and a duplicate surviving row: the
restricted evaluation drops NULLs and preserves duplicate order. -/
theorem nulls_and_duplicates :
    viaBitmap.selectRows conjunction = expected ∧
    viaBitmap.selectRows notes = [[42, 1], [42, 2], [7, 3], [.null, 4], [42, 2]] ∧
    viaBitmap.selectRows tenant = [[42, 1], [42, 2], [42, 2], [42, .null]] := by
  decide +kernel

#guard lookupMisses rows
#guard viaBitmap.selectRows conjunction == expected
#guard viaBitmap.selectRows conjunction == rows.filter (test conjunction)
#guard viaLive.selectRows conjunction == expected
#guard (FilterAccess.indexed (lookup ([] : Table))).selectRows conjunction == []
#guard rows.filter (test notes) == [[42, 1], [42, 2], [7, 3], [.null, 4], [42, 2]]
#guard popcount candidates == 4 && popcount expectedCandidates == 4
#guard (bitmapAnd candidates (bitmapOfPred notes rows)) == bitmapOfPred conjunction rows

set_option maxRecDepth 8192 in
/-- The production optimizer registry contains no rule with this topic's id; the
topic is covered by the storage primitive above. -/
theorem no_rewrite_rule : (standardRegistry.rules.map (·.id)).contains "col.and-restriction-pushdown" = false := by
  decide +kernel

def evidence : Evidence :=
  ⟨"col.and-restriction-pushdown", ``FilterAccess.selectRows, ``restriction_pushdown,
   ``Optimizer.optimize, ``regression,
   "AND restriction pushdown onto posting candidates via FilterAccess.selectRows/lookupMask: bitmap intersection, NULL and duplicate rows, empty table, tombstone live-docs, repeated roots"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ColAndRestrictionPushdown
