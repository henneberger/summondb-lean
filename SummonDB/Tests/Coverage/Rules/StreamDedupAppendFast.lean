import SummonDB.Stream.Updates.Distinct

namespace SummonDB.Tests.Coverage.StreamDedupAppendFast
open SummonDB.Stream

-- GAP: stream.dedup-append-fast covers the append-only state transition directly.
private def seen : Table := [[1],[.null]]
private def input : Table := [[2],[1],[2],[.null],[4],[3],[4]]
private def result := dedupKeepFirst seen input

theorem replay (s batch : Table) (h : ∀ row ∈ batch, row ∈ s) :
    dedupKeepFirst s batch = (s, []) := by
  induction batch with
  | nil => rfl
  | cons row rest ih =>
    have present : row ∈ s := h row (by simp)
    have tail := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simpa [dedupKeepFirst, List.foldl_cons, present] using tail

#guard result.1 == [[1],[.null],[2],[4],[3]]
#guard result.2 == [[2],[4],[3]]
#guard dedupKeepFirst result.1 input == (result.1, [])
#guard dedupKeepFirst seen [] == (seen, [])
#guard (dedupKeepFirst [] [[.null],[.null],[1],[1]]).2 == [[.null],[1]]
#guard (dedupKeepFirst result.1 [[3],[5],[2]]).2 == [[5]]

end SummonDB.Tests.Coverage.StreamDedupAppendFast
