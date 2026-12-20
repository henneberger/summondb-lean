import SummonDB.Storage.Summaries.MetadataAgg
import SummonDB.Storage.Pruning.Scan
import SummonDB.Storage.Search

/-!
## `col.topn-early-term` — Top-K threshold pruning in columnar summaries

Production scope that is really implemented:

* `SummonDB.Storage.canSkipTopNDesc` / `canSkipTopNAsc` (see
  `SummonDB/Storage/Summaries/MetadataAgg.lean`): a segment whose `[min, max]`
  zone-map range on the sort column cannot beat the running Top-K threshold is
  skipped, with `canSkipTopN{Asc,Desc}_sound` proving that no non-NULL row in a
  skipped segment can enter the answer.
* `SummonDB.Storage.TopFetch.boundedTopK` (`SummonDB/Metadata/Ordering/TopK.lean`)
  is the bounded Top-K buffer used by `SummonDB.Storage.topHits` for ranked
  search: `boundedTopK_length_le` bounds the retained buffer.

-- GAP: there is no WAND / Block-Max WAND posting-block skipping and no dynamic
-- threshold feedback loop in production; the per-block `max_score` pruning
-- described in the topic is not implemented, so no evidence is claimed for it.
-/

namespace SummonDB.Tests.Coverage.ColTopnEarlyTerm
open SummonDB.Storage

private def nums : Table := [[5], [1], [3], [.null], [3]]

private def seg : Segment := Segment.ofRows nums [0]

private def segNulls : Segment := Segment.ofRows [[.null], [.null]] [0]

set_option maxHeartbeats 4000000 in
#guard canSkipTopNDesc seg 0 (.scalar (.num 7)) == true
#guard canSkipTopNDesc seg 0 (.scalar (.num 5)) == false
#guard canSkipTopNDesc seg 0 (.scalar (.num 3)) == false
#guard canSkipTopNAsc seg 0 (.scalar (.num 1)) == true
#guard canSkipTopNAsc seg 0 (.scalar (.num 3)) == false
#guard canSkipTopNDesc segNulls 0 (.scalar (.num 0)) == true
#guard (segNulls.zone? 0) == some { bounds := none, hasNull := true, rowCount := 2, nullCount := 2 }

set_option maxHeartbeats 4000000 in
theorem desc_skip_boundary :
    canSkipTopNDesc seg 0 (.scalar (.num 7)) = true ∧
    canSkipTopNDesc seg 0 (.scalar (.num 5)) = false ∧
    canSkipTopNAsc seg 0 (.scalar (.num 1)) = true ∧
    canSkipTopNAsc seg 0 (.scalar (.num 3)) = false := by decide

theorem skipped_desc_has_no_competitive_row :
    canSkipTopNDesc seg 0 (.scalar (.num 7)) = true →
      ∀ r ∈ seg.rows, Row.atCol r 0 ≠ .null →
        cellLe (.scalar (.num 7)) (Row.atCol r 0) = false := by
  intro h r hr hnn
  exact canSkipTopNDesc_sound (Segment.ofRows_valid nums [0]) h r hr hnn

theorem skipped_asc_has_no_competitive_row :
    canSkipTopNAsc seg 0 (.scalar (.num 1)) = true →
      ∀ r ∈ seg.rows, Row.atCol r 0 ≠ .null →
        cellLe (Row.atCol r 0) (.scalar (.num 1)) = false := by
  intro h r hr hnn
  exact canSkipTopNAsc_sound (Segment.ofRows_valid nums [0]) h r hr hnn

private def hits : List Hit :=
  [((-.1 : ℚ), 0), ((-.9 : ℚ), 1), ((-.4 : ℚ), 2), ((-.1 : ℚ), 3)]

set_option maxHeartbeats 4000000 in
theorem bounded_buffer_boundary :
    TopFetch.boundedTopK (fun a b : Hit => decide (a.1 ≤ b.1)) 2 hits =
      [((-.9 : ℚ), 1), ((-.1 : ℚ), 0)] ∧
    (TopFetch.boundedTopK (fun a b : Hit => decide (a.1 ≤ b.1)) 0 hits) = [] ∧
    (TopFetch.boundedTopK (fun a b : Hit => decide (a.1 ≤ b.1)) 2 hits).length ≤ 2 := by
  refine ⟨by decide, by decide, ?_⟩
  exact TopFetch.boundedTopK_length_le _ 2 hits

end SummonDB.Tests.Coverage.ColTopnEarlyTerm
