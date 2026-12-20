import SummonDB.Storage.Summaries.MetadataAgg

namespace SummonDB.Tests.Coverage.ColSparsityMetadataCount
open Storage

-- GAP: col.sparsity-metadata-count tests the production metadata path and fallback.
-- It does not assert selection of a logical optimizer rule.
private def sparse : Table := [[.null],[0],[0],[.null],[7],[0],[3],[.null]]
private def segs : List Segment :=
  [Segment.ofRows [[.null],[0]] [0], Segment.ofRows [[0],[.null]] [0],
   Segment.ofRows [[7],[0],[3],[.null]] [0]]

theorem checked_counts (xs : List Segment) (h : xs.all (·.checkCountsAt 0) = true) :
    metaCountNonNull 0 xs =
      some ((concatSegments xs).countP (fun r => Row.atCol r 0 != .null)) :=
  metaCountNonNull_eq 0 xs fun s hs =>
    (Segment.checkCountsAt_iff s 0).mp (List.all_eq_true.mp h s hs)

#guard concatSegments segs == sparse
#guard segs.all (·.checkCountsAt 0)
#guard metaCountStar 0 segs == some 8
#guard metaCountNull 0 segs == some 3
#guard metaCountNonNull 0 segs == some 5
#guard metaCountNonNull 0 [] == some 0
#guard metaCountNonNull 0 [Segment.ofRows [[.null],[.null]] [0]] == some 0
#guard (metaCountNonNull 0 [Segment.ofRows sparse []]).isNone
#guard countStarChecked 0 [Segment.ofRows sparse []] == 8

end SummonDB.Tests.Coverage.ColSparsityMetadataCount
