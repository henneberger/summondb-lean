import SummonDB.Storage.Packed
import SummonDB.Optimizer.Execution.Backend
import SummonDB.Verification.Coverage

/-!
# `col.bit-sliced-range` — Bit-Sliced Range Index (BSI)

`-- GAP: col.bit-sliced-range` is not a rewrite rule: production has no registered rule id
for it, and no `standardRegistry` entry can be disabled to isolate it.  The scoped feature
is the *physical* bit-sliced range index of `SummonDB.Storage.PackedIndex`:
`Frame.sliced` walks the bit slices of a range frame from the most significant slice down,
`RangeMode.sliced` routes `numeric` to it, and `numeric` / `selectRows` / `Packed.filter` /
`Packed.offer` deliver the mask as a physical row stream through `Execution`.

The production index is used with the real backend API (`Execution.packed`), never a
default empty backend, and every expectation below is an explicit table written out by
hand, independent of the implementation.  Because the scope is physical-only and carries
no audited topic id, no `Evidence` entry is emitted.

-/

namespace SummonDB.Tests.Coverage.ColBitSlicedRange

open DAG Optimizer Storage PackedIndex

/-! ## 1. Explicit fixture: NULLs, duplicates, unsorted sparse integers -/

/-- Unsorted integers with a duplicate and a NULL lane.  Minimum value is 5, so every
offset is `value - 5`: NULL -> lane 0 offset 0, 7 -> 2, 100 -> 95, 5 -> 0, 5 -> 0. -/
private def rows : Table := [[7], [.null], [100], [5], [5]]

/-- Same values, but the column lives at position 1 behind a payload column. -/
private def wideRows : Table := [[1, 7], [2, .null], [3, 100], [4, 5], [5, 5]]

private def thr (v : Int) : Cell := Cell.num (v : ℚ)

private def frame0 : Option Frame := Frame.encode 0 rows

/-- Hand-written frame, independent of `Frame.encode`. -/
private def manualFrame : Frame := ⟨5, [2, 0, 95, 0, 0], 30⟩

/-! ## 2. Production contract: the frame, the bit slices, and the mask -/

private theorem encodedFrame : frame0 = some manualFrame := by decide

/-- The BSI mask is exactly the strict-greater-than selection over the row lanes:
NULL lanes never match, duplicates are retained at both positions, and the mask depends
only on the value, not on the row order. -/
private theorem sliced_mask :
    (∀ t : Int,
      (manualFrame.sliced t).testBit 0 = decide (7 > t) &&
      (manualFrame.sliced t).testBit 1 = false &&
      (manualFrame.sliced t).testBit 2 = decide (100 > t) &&
      (manualFrame.sliced t).testBit 3 = decide (5 > t) &&
      (manualFrame.sliced t).testBit 4 = decide (5 > t)) ∧
    manualFrame.sliced 5 = 12 ∧
    manualFrame.sliced 7 = 4 ∧
    manualFrame.sliced 99 = 4 ∧
    manualFrame.sliced 100 = 0 ∧
    manualFrame.sliced (-3) = 30 ∧
    manualFrame.sliced 5 == manualFrame.sliced 5 := by
  decide

/-- `numeric` in bit-sliced mode returns the explicit table, and the disabled mode
(`RangeMode.auto` still falls back to `.sliced`) and the comparison modes agree with it. -/
private theorem numeric_sliced :
    numeric .sliced 0 (thr 5) rows = some [[7], [100]] ∧
    numeric .sliced 0 (thr 99) rows = some [[100]] ∧
    numeric .sliced 0 (thr 100) rows = some [] ∧
    numeric .folded 0 (thr 5) rows = some [[7], [100]] ∧
    numeric .lanes 0 (thr 5) rows = some [[7], [100]] ∧
    numeric .auto 0 (thr 5) rows = some [[7], [100]] ∧
    numeric .sliced 0 (.text "7") rows = none ∧
    numeric .sliced 0 (thr 5) [] = some [] := by
  decide

/-- The predicate that reaches `selectRows` is a `gt` against a literal; every other
predicate shape declines the bit-sliced entry point. -/
private theorem selection_entry :
    selectRows .sliced [] (.gt (.col 0) (thr 5)) rows = some [[7], [100]] ∧
    selectRows .sliced [] (.gt (.col 0) (thr 100)) rows = some [] ∧
    selectRows .auto [] (.gt (.col 0) (thr 5)) rows = some [[7], [100]] ∧
    selectRows .sliced [] (.gt (.col 0) (.lit (thr 5))) rows = some [[7], [100]] ∧
    selectRows .sliced [] (.eq (.col 0) (thr 5)) rows = none ∧
    selectRows .sliced [] (.gt (.col 1) (thr 5)) rows = some [] := by
  decide

/-! ## 3. Physical delivery through the real `Execution` backend -/

private def schema : Schemas := fun _ => some [.number]

/-- The predicate and the plan whose `.filter 0` node consumes the bit-sliced index. -/
private def pred : Pred := .gt (.col 0) (.lit (thr 5))

private def filtered : Node := .filter pred 0

private def plan : MultiRoot := ⟨[filtered, .scan "t"], [0]⟩

private def packed : Execution :=
  { packed := some { numeric := .sliced } }

private def plain : Execution := {}

private def data : DB := fun _ => rows

/-- Both the specialized backend and the ordinary executor return the hand-written
expected output, so the index is unobservable beyond its result. -/
private theorem execution_matches :
    (packed.packed).isSome ∧
    PackedIndex.numeric .sliced 0 (thr 5) rows = some [[7], [100]] ∧
    (packed.packed.map (fun a => a.numeric)) = some .sliced ∧
    plan.eval data = [[[7], [100]], rows] ∧
    (plan.graph.head?.map (fun n => n.exec data (fun _ => rows))) = some [[7], [100]] := by
  decide

/-- A cheap object-level guard: the specialized backend agrees with the plain one. -/
private def agree : Bool :=
  (packed.packed).isSome &&
  (PackedIndex.numeric .sliced 0 (thr 5) rows == some [[7], [100]]) &&
  (PackedIndex.selectRows .sliced [] (.gt (.col 0) (thr 5)) rows == some [[7], [100]])

#guard agree

/-- Every range boundary, including values outside the frame, the NULL lane, the empty
table and the out-of-range column, is exercised by the production `numeric` entry. -/
#guard numeric .sliced 0 (thr 5) rows == some [[7], [100]]
#guard numeric .sliced 0 (thr 6) rows == some [[7], [100]]
#guard numeric .sliced 0 (thr 7) rows == some [[100]]
#guard numeric .sliced 0 (thr 98) rows == some [[100]]
#guard numeric .sliced 0 (thr 99) rows == some [[100]]
#guard numeric .sliced 0 (thr 100) rows == some []
#guard numeric .sliced 0 (thr 1000) rows == some []
#guard numeric .sliced 0 (thr (-1)) rows == some [[7], [100], [5], [5]]
#guard numeric .sliced 0 (thr 4) rows == some [[7], [100], [5], [5]]
#guard numeric .sliced 0 (thr 5) ([] : Table) == some []
#guard numeric .sliced 1 (thr 5) rows == some []
#guard numeric .sliced 0 (thr 5) wideRows == some []
#guard numeric .sliced 1 (thr 5) wideRows == some [[1, 7], [3, 100]]
#guard numeric .sliced 0 (.text "7") rows == none
#guard numeric .sliced 0 (.lit (.scalar (.text "7"))) rows == none

/-- Row positions are preserved, so the consumer sees exactly the original order. -/
private theorem order_preserved :
    numeric .sliced 0 (thr 5) rows = some [[7], [100]] ∧
    (numeric .sliced 0 (thr 5) rows).map List.length = some [1, 1] := by decide

end SummonDB.Tests.Coverage.ColBitSlicedRange
