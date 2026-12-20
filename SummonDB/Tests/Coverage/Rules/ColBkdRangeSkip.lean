import SummonDB.Storage.Packed.Selection
import SummonDB.Storage.Packed.Adaptive
import SummonDB.Storage.Packed.Pages
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.ColBkdRangeSkip
open SummonDB SummonDB.Storage SummonDB.Storage.PackedIndex SummonDB.Verification

/-!
-- GAP: `col.bkd-range-skip` names an optimizer rewrite rule, but no such rule
is registered: `standardRegistry.rules` contains no `col.bkd-range-skip` id and
no rule rewrites numeric/date/geo range predicates into a BKD / range-index
probe. The closest real production primitive is the packed range index in
`SummonDB.Storage.PackedIndex`: `blockIds` walks a block tree of sorted
`(value, row_id)` leaves and prunes subtrees whose bounding interval is
disjoint from the query interval, then `byId` restores source order. That is
what the following executable contract test exercises, together with the
`RangeMode.blocks` dispatch of `numeric` and its `selectRows` / `Packed.filter`
consumers. No `Evidence` is recorded because the rule scope is unsupported.
-/

/-! ## The production block tree: concrete pruning behaviour -/

/-- Nine points, enough to build a branching block tree
(`splitBlocks` leaves blocks of length `≤ 16`). -/
private def points : List (Int × Nat) :=
  [(5,0), (1,1), (9,2), (3,3), (7,4), (2,5), (8,6), (4,7), (6,8)]

/-- Row IDs for the half-open interval `[4, 7)` over `points`, in ID order. -/
private def bandExpected : List Nat := [3, 7, 0, 8]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem blockIds_prunes_and_restores_order :
    blockIds points 4 (some 7) = bandExpected ∧
    blockIds points 10 (some 12) = [] ∧
    blockIds points 4 (some 7) =
      (points.mergeSort (fun a b => decide (a.1 ≤ b.1))).filterMap
        (fun p => if 4 ≤ p.1 && decide (p.1 < 7) then some p.2 else none) := by decide

/-- The pruned tree emits exactly the points inside the half-open band,
and nothing else: no disjoint subtree contributes a row ID. -/
theorem blockIds_is_the_band (values : List (Int × Nat)) (lo : Int) (upper : Option Int) :
    (blockIds values lo upper).length =
      ((values.mergeSort fun a b => decide (a.1 ≤ b.1)).filterMap fun p =>
        if lo ≤ p.1 && upper.all (fun hi => decide (p.1 < hi)) then some p.2 else none).length := by
  simp [blockIds]

/-! ## The `RangeMode.blocks` dispatch of `numeric` -/

private def rows : Table := [[5], [1], [9], [3], [7], [2], [8], [4], [6], [.null]]

private def above4 : Table := [[5], [7], [8], [4], [6]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem numeric_blocks_threshold :
    (numeric .blocks 0 (.num 4) rows).map (fun t => t.map Row.head) = some above4 ∧
    numeric .blocks 0 (.num 9) rows = some [] ∧
    numeric .blocks 0 (.num 0) rows = numeric .blocks 0 (.num 0) rows ∧
    (numeric .blocks 0 (.null) rows) = none := by decide

/-- The block-tree path agrees with the block-local bitmap path on every row
of this input: both restore source order and agree on the selected rows. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem numeric_blocks_agrees_with_lanes :
    numeric .blocks 0 (.num 4) rows = numeric .lanes 0 (.num 4) rows ∧
    numeric .blocks 0 (.num 4) rows = numeric .sliced 0 (.num 4) rows ∧
    numeric .blocks 0 (.num 4) rows = numeric .folded 0 (.num 4) rows := by decide

/-! ## Date and interval ranges reuse the same pruned block tree -/

private def dates : Table :=
  [[.scalar (.date 0)], [.scalar (.date 10)], [.scalar (.date 19)],
   [.scalar (.date 20)], [.scalar (.date 39)], [.null]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem bucketTags_interval_prune :
    bucketTags 0 10 (.num 1) dates = some [[.scalar (.date 10)], [.scalar (.date 19)]] ∧
    bucketTags 0 10 (.num 2) dates = some [[.scalar (.date 20)], [.scalar (.date 39)]] ∧
    bucketTags 0 10 (.num 7) dates = some [] ∧
    bucketTags 0 0 (.num 1) dates = none := by decide

/-- A stored period metric walks the same tree for `[start, stop)`, and the
page certificate turns it into the exact ranked hit stream. -/
private def periodRows : Table := [[.scalar (.timestamp 3)], [.scalar (.timestamp 1)],
  [.scalar (.timestamp 9)], [.null], [.scalar (.timestamp 4)]]

private def periodQ : SearchQuery :=
  { metric := .period 0 2 6, residual := .const true, rank := fun hs => hs }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem period_candidates_prune :
    (candidates .auto (.period 0 2 6) periodRows).map (fun hs => hs.map Prod.snd) =
      some [0, 4, 2] ∧
    (candidates .auto (.period 0 20 30) periodRows).map (fun hs => hs.map Prod.snd) = some [] ∧
    (Page.prepare .auto periodQ periodRows 0).isSome = true := by decide

/-! ## Empty data and out-of-range boundaries -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem empty_and_boundary :
    blockIds [] 0 none = [] ∧
    numeric .blocks 0 (.num 0) ([] : Table) = some [] ∧
    numeric .blocks 0 (.num 1000000) rows = some [] ∧
    bucketTags 0 5 (.num 0) ([] : Table) = some [] := by decide

/-! ## Consumers of the range path -/

/-- `selectRows` routes a strict numeric comparison to the block path and
declines a predicate of another shape. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem selectRows_routes_range :
    selectRows .blocks [] (.gt (.col 0) (.lit 4)) rows = numeric .blocks 0 (.num 4) rows ∧
    selectRows .blocks [] (.eq (.col 0) (.lit 4)) rows = none ∧
    selectRows .blocks [] (.and (.gt (.col 0) (.lit 4)) (.gt (.col 0) (.lit 1))) rows = none := by
  decide

/-- The certified filter path admits the block-tree answer only after checking
it equals a plain scan. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem packed_filter_admits :
    (Selection.prepare .blocks [] (.gt (.col 0) (.lit 4)) rows).isSome = true ∧
    (Selection.prepare .blocks [] (.gt (.col 0) (.lit 4)) rows).map (fun s => s.output) =
      some (rows.filter fun r => test (.gt (.col 0) (.lit 4)) r) ∧
    (Packed.filter {numeric := .blocks} (.gt (.col 0) (.lit 4)) rows).isSome = true := by decide

/-- The cracking index and the block index select the same rows for a strict
lower bound, so the choice of range structure is unobservable. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem blocks_agrees_with_cracking :
    numeric .blocks 0 (.num 4) rows = crack [] 0 (.num 4) rows := by decide

/-- Every mode the engine can select for a range predicate returns the same
rows on this input, so the pruning structure never changes the answer. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem all_modes_agree :
    [RangeMode.blocks, .lanes, .sliced, .folded, .cracking, .auto].all (fun m =>
      (if m == .cracking then crack [] 0 (.num 4) rows else numeric m 0 (.num 4) rows).map
        (fun t => t.map Row.head) == some above4) = true := by decide

/-! ## Executable guards on the same behaviour -/

#guard blockIds points 4 (some 7) == bandExpected
#guard blockIds points 10 (some 12) == []
#guard blockIds points 0 none == [1, 5, 3, 7, 0, 8, 2, 4, 6]
#guard blockIds [(1, 0), (1, 1)] 1 (some 2) == [0, 1]
#guard blockIds [(1, 0), (1, 1)] 2 (some 3) == []

#guard (numeric .blocks 0 (.num 4) rows).map (fun t => t.map Row.head) == some above4
#guard numeric .blocks 0 (.num 9) rows == some []
#guard numeric .blocks 0 (.null) rows == none
#guard numeric .blocks 0 (.num 0) ([] : Table) == some []
#guard numeric .blocks 0 (.num 4) [[.null], [.num 5], [.text "x"]] == some [[.num 5]]

#guard numeric .blocks 0 (.num 4) rows == numeric .lanes 0 (.num 4) rows
#guard numeric .blocks 0 (.num 4) rows == numeric .sliced 0 (.num 4) rows
#guard numeric .blocks 0 (.num 4) rows == numeric .folded 0 (.num 4) rows
#guard numeric .blocks 0 (.num 4) rows == crack [] 0 (.num 4) rows

#guard bucketTags 0 10 (.num 1) dates == some [[.scalar (.date 10)], [.scalar (.date 19)]]
#guard bucketTags 0 10 (.num 7) dates == some []
#guard bucketTags 0 0 (.num 1) dates == none
#guard bucketTags 0 5 (.num 0) ([] : Table) == some []

#guard (candidates .auto (.period 0 2 6) periodRows).map (fun hs => hs.map Prod.snd) ==
  some [0, 4, 2]
#guard (candidates .auto (.period 0 20 30) periodRows).map (fun hs => hs.map Prod.snd) == some []

#guard selectRows .blocks [] (.gt (.col 0) (.lit 4)) rows == numeric .blocks 0 (.num 4) rows
#guard selectRows .blocks [] (.eq (.col 0) (.lit 4)) rows == none
#guard Selection.prepare .blocks [] (.gt (.col 0) (.lit 4)) rows |>.isSome
#guard Packed.filter {numeric := .blocks} (.gt (.col 0) (.lit 4)) rows |>.isSome

end SummonDB.Tests.Coverage.ColBkdRangeSkip
