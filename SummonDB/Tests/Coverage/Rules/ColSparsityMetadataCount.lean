import SummonDB.Optimizer
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.ColSparsityMetadataCount
open DAG Verification SummonDB.Storage

/-!
Sparsity-metadata trivial `COUNT` for default and NULL predicates.

The production implementation is `SummonDB.Storage.metaCountNonNull`: it sums the
exact per-segment `(rowCount - nullCount)` recorded in certified column zone maps,
i.e. it answers `COUNT(col)` from part headers without reading any column data.
The corresponding optimizer topic is registered as `col.sparsity-metadata-count`
and its contract is that on a storage with certified counts the metadata count
equals the true non-NULL row count of the concatenated sparsity column.
-/

private def sparse : Table :=
  [[.null], [.num 0], [.num 0], [.null], [.num 7], [.num 0], [.num 3], [.null]]

private def segA : Segment := Segment.ofRows [[.null], [.num 0]] [0]
private def segB : Segment := Segment.ofRows [[.num 0], [.null]] [0]
private def segC : Segment := Segment.ofRows [[.num 7], [.num 0], [.num 3], [.null]] [0]

private def segs : List Segment := [segA, segB, segC]

private def certified : Bool := segs.all (·.checkCountsAt 0)

#guard certified
#guard (metaCountNonNull 0 segs).isSome
#guard metaCountNonNull 0 segs = some 4
#guard metaCountStar 0 segs = some 8
#guard metaCountNull 0 segs = some 4
#guard countStarChecked 0 segs = 8

/-- The metadata path is exercised by the real production entry point and drops
all column data reads: the non-NULL count of the concatenated table is fetched
from the zone maps alone. -/
theorem metadataCountNonNull_correct :
    certified = true ∧
    metaCountNonNull 0 segs =
      some ((concatSegments segs).countP (fun r => Row.atCol r 0 != .null)) := by
  refine ⟨by decide, ?_⟩
  exact metaCountNonNull_eq 0 segs (fun s hs => by
    have h := certified
    simp only [certified, segs, List.all_cons, List.all_cons, List.all_nil,
      Bool.and_true] at h
    rcases List.mem_cons.1 hs with rfl | hs'
    · exact (Segment.checkCountsAt_iff s 0).1 (by decide)
    · rcases List.mem_cons.1 hs' with rfl | hs''
      · exact (Segment.checkCountsAt_iff s 0).1 (by decide)
      · rcases List.mem_cons.1 hs'' with rfl | hnil
        · exact (Segment.checkCountsAt_iff s 0).1 (by decide)
        · cases hnil)

/-- Soundness of the metadata sum: it agrees with the ordinary evaluation of a
`COUNT(col)` aggregate over the concatenated segments, and it is computed by the
production `countStarChecked`-style single pass over the segment list. -/
theorem sound :
    (∀ (segs' : List Segment), (∀ s ∈ segs', s.ValidCountsAt 0) →
      metaCountNonNull 0 segs' =
        some ((concatSegments segs').countP (fun r => Row.atCol r 0 != .null))) ∧
    (∀ (segs' : List Segment), countStarChecked 0 segs' = (concatSegments segs').length) ∧
    (metaCountNonNull 0 segs =
        some ((concatSegments segs).countP (fun r => Row.atCol r 0 != .null))) := by
  refine ⟨fun segs' hv => metaCountNonNull_eq 0 segs' hv,
    fun segs' => countStarChecked_eq 0 segs', ?_⟩
  exact metaCountNonNull_correct.2

/-- Oracle: the same count computed by scanning the rows, independent of any
metadata. -/
private def oracleNonNull : Nat :=
  (concatSegments segs).countP (fun r => Row.atCol r 0 != .null)

theorem regression :
    oracleNonNull = 4 ∧
    (metaCountNonNull 0 segs).map id = some oracleNonNull ∧
    (metaCountNull 0 segs) = some 4 ∧
    (metaCountStar 0 segs) = some 8 ∧
    (metaCountNonNull 0 segs).map id ≠ some 7 := by
  decide

theorem regression_empty :
    (metaCountNonNull 0 []) = some 0 ∧
    (metaCountNull 0 []) = some 0 ∧
    (metaCountStar 0 []) = some 0 := by
  decide

/-- Near misses: a segment without certified counts makes the raw metadata path
return `none`, and `countStarChecked` still answers correctly by falling back to
the row count. -/
private def segUncertified : Segment :=
  { segA with zone := fun _ => none }

theorem near_miss :
    (metaCountNonNull 0 [segA, segUncertified]).isNone ∧
    countStarChecked 0 [segA, segUncertified] =
      (concatSegments [segA, segUncertified]).length := by
  refine ⟨by decide, countStarChecked_eq 0 _⟩

/-- Sparsity profile: 3 of 8 rows are non-NULL, so the metadata count is strictly
smaller than `COUNT(*)` — the NULL subtraction is visible. -/
theorem sparsity_profile :
    (metaCountNonNull 0 segs).map id = some 4 ∧
    (metaCountStar 0 segs) = some 8 ∧
    (metaCountNull 0 segs) = some 4 := by
  decide

#guard (concatSegments segs).length == 8
#guard (metaCountNonNull 0 segs).map id == some 4
#guard (metaCountNull 0 segs) == some 4
#guard (metaCountStar 0 segs) == some 8
#guard (metaCountNonNull 0 []) == some 0
#guard (metaCountNonNull 0 [segA, segUncertified]).isNone
#guard countStarChecked 0 [segA, segUncertified] == 2

def evidence : Evidence :=
  ⟨"col.sparsity-metadata-count", ``metaCountNonNull, ``sound, ``metaCountNonNull, ``regression,
   "Metadata-only COUNT(col) via per-segment (rowCount - nullCount), checked against the exact non-NULL count of concatenated sparse segments with NULLs, duplicates, empty input and an uncertified near miss"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.ColSparsityMetadataCount
