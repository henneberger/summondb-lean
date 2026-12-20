import SummonDB.Verification.Coverage
import SummonDB.Storage.Summaries.Bitmap
import SummonDB.Storage.RowIds

/-!
## Physical row-id access: certified position extraction and gathering

`-- GAP:` The `access.tid-scan` catalogue topic has **no** production rewrite to test:
no rule with that id exists in `standardRegistry.rules`, there is no `tidScan` pass,
no `.tid` `Pred` constructor and no physical tuple-identifier scan `Node`. The declared
scope ("direct heap access by tuple identifier when a query filters on the physical row
id") is therefore not proved here, and no `Evidence` entry is emitted for it.

This file pins the closest **real** production primitive instead: reading a table at
stable physical 0-based row positions — certified position extraction
`Storage.bitmapRowIds` over an aligned predicate mask, and certified random access
`Storage.RowIndex.gather` (position `i` fetches row `i`; a position at or past the end of
the heap fetches the empty row and never a neighbouring tuple).
-/

namespace SummonDB.Tests.Coverage.AccessTidScan
open DAG Verification SummonDB.Storage

/-! ## Fixtures: a heap, its position index and two position restrictions -/

/-- The physical heap. Column 0 is the page; the position in the list is the row id. -/
private def heap : Table :=
  [[0, 0], [0, 3], [.null], [1, 2], [0, 3], [1, 0], [0, 4]]

/-- Row-id restriction selecting tuples whose leading cell equals 3. -/
private def pointPred : Pred := .eq (.col 1) (.lit 3)

/-- Row-id range restriction pinned between two absolute positions. -/
private def rangePred : Pred := .and (.gt (.col 1) (.lit 0)) (.gt (.lit 4) (.col 1))

/-- A restriction that matches nothing in the heap: a valid near miss. -/
private def absentPred : Pred := .eq (.col 1) (.lit 99)

/-- The row-id index over the heap, carrying its certified representation proof. -/
private def index : RowIndex heap := ⟨heap.toArray, by simp⟩

/-- Positions selected by the point restriction. -/
private def pointIds : List Nat := bitmapRowIds (bitmapOfPred pointPred heap)

/-- Positions selected by the range restriction. -/
private def rangeIds : List Nat := bitmapRowIds (bitmapOfPred rangePred heap)

/-- Explicit expected positions, written out independently of the implementation. -/
private def expectedPointIds : List Nat := [1, 4]

private def expectedRangeIds : List Nat := [1, 3, 4]

/-- Explicit expected fetched rows for the point restriction. -/
private def expectedPointRows : Table := [[0, 3], [0, 3]]

/-- Explicit expected fetched rows for the range restriction. -/
private def expectedRangeRows : Table := [[0, 3], [1, 2], [0, 3]]

/-- Positions both restrictions must reject: the NULL row, the unmatched leading value
at positions 0 and 5, and the far tuple at position 6. -/
private def misses : List Nat := [0, 2, 5, 6]

/-- Identifiers at or past the end of the heap, including the exact-end boundary. -/
private def outOfRange : List Nat := [7, 8, 100]

/-! ## The certified contract -/

/-- **Position extraction is exact.** The physical positions that `bitmapRowIds` reads
out of a predicate's aligned mask are precisely the heap positions whose row satisfies
the predicate, in heap order and with heap multiplicity: no position is invented and no
matching position is dropped. -/
private theorem bitmapRowIds_zipIdx_aux (p : Pred) (rows : Table) (k : Nat) :
    ((rows.map (test p)).zipIdx k).filterMap (fun x => if x.1 then some x.2 else none) =
      (rows.zipIdx k).filterMap (fun (r, i) => if test p r then some i else none) := by
  induction rows generalizing k with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons, List.zipIdx_cons, List.filterMap_cons]
    cases test p r <;> simp [ih (k + 1)]

theorem bitmapRowIds_eq_filter_positions (p : Pred) (rows : Table) :
    bitmapRowIds (bitmapOfPred p rows) =
      (rows.zipIdx.filterMap fun (r, i) => if test p r then some i else none) :=
  bitmapRowIds_zipIdx_aux p rows 0

/-- **Positive boundary: in-range identifiers fetch exactly their own tuple**, and the
mask-derived position lists are the explicitly expected ones. -/
theorem selected_positions :
    pointIds = expectedPointIds ∧ rangeIds = expectedRangeIds ∧
    index.gather pointIds = expectedPointRows ∧
    index.gather rangeIds = expectedRangeRows ∧
    index.gather [0] = [[0, 0]] ∧ index.gather [6] = [[0, 4]] := by
  decide +kernel

/-- **Out-of-range identifiers.** A physical position at or past the end of the heap
never errors and never yields a neighbouring row — it fetches the empty row, so an
over-long identifier cannot silently read another tuple. The exact-end boundary `7` and
everything beyond it shorten to `[]`, while the last real position `6` still resolves. -/
theorem gather_out_of_range :
    index.gather [7] = [[]] ∧ index.gather [8] = [[]] ∧
    index.gather [100] = [[]] ∧ index.gather [6, 7] = [[0, 4], []] ∧
    index.gather [6] = [[0, 4]] := by
  decide +kernel

/-- **NULLs, duplicates and near misses.** The NULL row occupies a real position and is
reachable by identifier, yet no restriction's position list mentions it; the duplicated
tuple at positions 1 and 4 is fetched once per heap occurrence; every miss position is
rejected by both restrictions; and a restriction matching nothing yields no positions. -/
theorem null_duplicates_and_near_misses :
    index.gather [2] = [[.null]] ∧
    2 ∉ pointIds ∧ 2 ∉ rangeIds ∧
    pointIds.countP (· == 4) == 1 ∧ pointIds.countP (· == 1) == 1 ∧
    (index.gather pointIds).length = 2 ∧ (index.gather rangeIds).length = 3 ∧
    misses.all (fun i => (bitmapOfPred pointPred heap)[i]! == false &&
      (bitmapOfPred rangePred heap)[i]! == false) ∧
    bitmapRowIds (bitmapOfPred absentPred heap) = [] ∧
    outOfRange.all (fun i => index.gather [i] == [[]]) := by
  decide +kernel

/-- **Empty data.** An empty heap has no physical positions, and gathering an empty
position list yields no rows. -/
theorem empty_heap :
    bitmapRowIds (bitmapOfPred pointPred ([] : Table)) = [] ∧
    bitmapRowIds (bitmapOfPred rangePred ([] : Table)) = [] ∧
    index.gather ([] : List Nat) = [] := by
  decide +kernel

/-- **Shared consumers and repeated roots.** Two consumers of the same heap observe the
same physical positions, a repeated root keeps its count and order, and the fetched
tuple appears once per heap occurrence rather than once per heap row. The gathered rows
coincide with the predicate's own filtered rows. -/
theorem shared_consumers :
    [0, 1, 0].map (fun _ => index.gather pointIds) =
      [expectedPointRows, expectedPointRows, expectedPointRows] ∧
    [index.gather pointIds, index.gather rangeIds].map List.length = [2, 3] ∧
    index.gather pointIds == heap.filter (test pointPred) ∧
    index.gather rangeIds == heap.filter (test rangePred) := by
  decide +kernel

/-! ## Regression: one executable check over the explicit expectations -/

private def contract : Bool :=
  index.gather pointIds == expectedPointRows &&
  index.gather rangeIds == expectedRangeRows &&
  pointIds == expectedPointIds &&
  rangeIds == expectedRangeIds &&
  misses.all (fun i => (bitmapOfPred pointPred heap)[i]! == false &&
    (bitmapOfPred rangePred heap)[i]! == false) &&
  outOfRange.all (fun i => index.gather [i] == [[]]) &&
  index.gather [2] == [[.null]] &&
  bitmapRowIds (bitmapOfPred absentPred heap) == [] &&
  index.gather [] == ([] : Table) &&
  index.gather pointIds == heap.filter (test pointPred) &&
  index.gather rangeIds == heap.filter (test rangePred)

/-- The regression is backed by a proved statement rather than a lone computation. -/
theorem contract_holds : contract = true := by decide +kernel

#guard contract

/-! ## No rewrite applies: the optimizer leaves the plan untouched

No rule carries this topic's id, so every strategy must return the original plan, the
original rows and the baseline cost. -/

private def q : MultiRoot :=
  ⟨[.filter pointPred 1, .filter rangePred 0, .scan "heap"], [0, 1, 0]⟩

private def sources : Schemas := fun _ => some [.number, .number]

private def data : DB := fun _ => heap

private def opt : Optimizer :=
  { stats := { rows := fun _ => 7, selectivity := fun _ => 4 },
    registry := standardRegistry }

private def request (strategy : Strategy) : OptimizationRequest :=
  { plan := q, sources, strategy, disabled := standardRegistry.rules.map (·.id) }

private def check (strategy : Strategy) : Bool := Id.run do
  let some r := opt.optimize (request strategy) | return false
  return r.plan == q &&
    r.execute data == q.eval data &&
    r.cost == opt.objective q &&
    r.plan.validate sources == q.validate sources

#guard check .exact
#guard check (.bounded 1)
#guard check (.hep 1)

end SummonDB.Tests.Coverage.AccessTidScan
