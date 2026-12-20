import SummonDB.Metadata.Ordering.TopK

/-!
-- GAP: There is no registered production rule with id `agg.group-trim` (nor any
   "stage-level top-K group trimming" rewrite) in `standardRegistry`. The aggregate
   registries (`SummonDB/Rules/Aggregate/Registry.lean`) contain only exact rules such as
   `agg.groupby-top-key` / `col.topn-metric-first`, which re-order the aggregation and
   never drop group rows. Because the described trimming is *approximate* (it may drop
   borderline tail groups whose merged aggregate would have won), no soundness theorem
   "trim preserves `MultiRoot.eval`" can exist, and we therefore omit `Evidence`.

   This test instead pins the closest REAL production primitive for bounded Top-K
   trimming: `topKSlice` and its verified engine `TopFetch.boundedTopK`
   (`SummonDB/Metadata/Ordering/TopK.lean`). `topKSlice` is exactly the "sort and
   truncate to a cap" operation a worker stage would apply to its intermediate
   `(key, agg)` group table before shipping partial results upstream. We assert its
   concrete outputs (an explicit expected table), its length contract, positive/negative
   boundary caps, and NULL / duplicate / empty input coverage.
-/

namespace SummonDB.Tests.Coverage.AggGroupTrim
open SummonDB

/-! ## Fixtures: a single worker's intermediate `(product_id, rev)` group table -/

/-- Intermediate local group table: one row per key `product_id`, one `SUM(rev)` column. -/
private def localGroups : Table :=
  [[1, 100], [2, 300], [3, 200], [4, 50], [5, 250]]

/-- `ORDER BY rev DESC` over the aggregate column (col 1), NULLs last by default. -/
private def revDesc : List SortKey := [{ col := 1, descending := true }]

/-- Trim the local table to the safety cap `M = 2` (top-2 by `rev DESC`). -/
private def trimmed : Table := topKSlice revDesc 0 2 localGroups

/-! ## Concrete expected trimming results (independent, explicitly written) -/

-- Top-2 by `rev DESC`: keys 2 (300) and 5 (250); tail groups 3, 1, 4 are dropped.
#guard trimmed == [[2, 300], [5, 250]]
-- Trimming strictly reduces the shipped table (2 rows out of 5).
#guard trimmed.length == 2 && localGroups.length == 5 && trimmed.length < localGroups.length

-- A cap `M >= |table|` keeps all 5 groups, ordered by `rev DESC`.
#guard topKSlice revDesc 0 10 localGroups == orderRows revDesc localGroups
#guard (topKSlice revDesc 0 10 localGroups).length == 5

-- A cap of 0 trims everything away.
#guard topKSlice revDesc 0 0 localGroups == []

-- A non-zero offset skips the winner: `OFFSET 1 FETCH 2` -> ranks 2 and 3.
#guard topKSlice revDesc 1 2 localGroups == [[5, 250], [3, 200]]

/-! ## Boundary inputs: NULLs, duplicates, and the empty table -/

/-- A NULL aggregate value must not win a `DESC` race (NULLs sort last). -/
private def withNull : Table := [[1, 100], [2, .null], [3, 200], [4, 50]]
#guard topKSlice revDesc 0 2 withNull == [[3, 200], [1, 100]]

/-- Duplicate aggregate values keep all their rows (trim is by count, not by dedup). -/
private def dupVals : Table := [[1, 300], [2, 300], [3, 40]]
#guard topKSlice revDesc 0 2 dupVals == [[1, 300], [2, 300]]
#guard topKSlice revDesc 0 3 dupVals == [[1, 300], [2, 300], [3, 40]]

/- An empty input trims to the empty table for any cap. -/
#guard topKSlice revDesc 0 3 ([] : Table) == ([] : Table)

/- The verified engine `boundedTopK` on a total preorder equals the take of the sort. -/
#guard TopFetch.boundedTopK (· ≤ ·) 3 [5, 1, 4, 2, 3] == [1, 2, 3]
#guard TopFetch.boundedTopK (· ≤ ·) 0 [1, 2, 3] == []
#guard TopFetch.boundedTopK (· ≤ ·) 4 [1, 2, 3] == [1, 2, 3]

/-! ## The trim trigger: "table larger than the safety cap" -/

/-- Trimming is triggered exactly when the local table exceeds the safety cap `M`. -/
private def exceedsCap (t : Table) (cap : Nat) : Bool := cap < t.length

theorem trim_trigger :
    exceedsCap localGroups 2 = true ∧
    exceedsCap localGroups 5 = false ∧
    exceedsCap localGroups 10 = false ∧
    exceedsCap ([] : Table) 0 = false := by
  decide

/-! ## Contract of the production primitive -/

/-- The production `topKSlice` never emits more rows than the requested cap. -/
theorem trim_within_cap :
    (topKSlice revDesc 0 2 localGroups).length ≤ 2 ∧
    (topKSlice revDesc 0 10 localGroups).length ≤ 10 :=
  ⟨topKSlice_length_le revDesc 0 2 localGroups,
   topKSlice_length_le revDesc 0 10 localGroups⟩

/-- The cap bound also holds for the `OFFSET`-shifted slice. -/
theorem trim_offset_within_cap :
    (topKSlice revDesc 1 2 localGroups).length ≤ 2 :=
  topKSlice_length_le revDesc 1 2 localGroups

end SummonDB.Tests.Coverage.AggGroupTrim
