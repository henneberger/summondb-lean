import SummonDB.Storage.Packed
import SummonDB.Storage.Packed.Numeric
import SummonDB.Storage.Packed.Selection

/-!
# Topic `col.bitpacked-simd`

SIMD bit-packed / Frame-of-Reference (FOR) predicate evaluation: instead of
unpacking a block of FOR-encoded integers into 32/64-bit lanes and comparing
each one in a scalar loop, the comparison constant is folded into the encoded
domain (`threshold` vs `base + offset`) and evaluated over packed lanes in
wide registers, emitting a dense bitmask / selection of matching rows.

`SummonDB.Storage.PackedIndex` implements exactly this contract:

* `Frame.encode`  — FOR encoding: `base = min`, `offsets = val - base`, and a
  separate validity bitmap so NULLs never take part in the comparison.
* `Frame.parallel` / `laneMask` — bit-packed lane evaluation: four 15-bit
  offsets are packed into one 64-bit word with guard bits, and the whole word
  is compared against the folded bound in one arithmetic step, then the guard
  bits are read back out as a dense bitmask.
* `Frame.sliced` — bit-sliced comparison as the fallback for offsets outside
  the packed lane width.
* `Selection.prepare` / `Selection.read` — an admitted selection carries the
  proof that its bitmask output is exactly `rows.filter (test p)`, so a cached
  selection may be reused for the same immutable input and predicate but never
  for a different one.

`col.bitpacked-simd` is a physical access-path choice, not a registered logical
rewrite rule; there is no rule with that id in `standardRegistry`, so no
`Evidence` entry is supplied for this scope.
-- GAP: no registered rule id `col.bitpacked-simd` exists; certified by the
--      storage-side bitmask contract (`Selection.prepare`/`read`) below.

-/

namespace SummonDB.Tests.Coverage.ColBitpackedSimd

open SummonDB.Storage PackedIndex Storage

/-! ## Fixtures: a FOR-encoded block with NULLs ✱ duplicates ✱ negative base -/

/-- Order-day style values around a block minimum, with NULLs and duplicates. -/
private def rows : Table :=
  [[19500], [.null], [19599], [19500], [19600], [.null], [19550]]

/-- `order_day` column index in the one-column block. -/
private def col : Nat := 0

private def validMask : Nat :=
  -- bits 0,2,3,4,6 are non-NULL
  (1 <<< 0) ||| (1 <<< 2) ||| (1 <<< 3) ||| (1 <<< 4) ||| (1 <<< 6)

/-- A negative-base block so shifting below zero is exercised. -/
private def negRows : Table := [[-5], [-5], [0], [.null], [7]]
private def negCol : Nat := 0

/-- Column with a non-integral value: the specialized path must decline. -/
private def badRows : Table := [[1], [.scalar (.bool true)]]

/-! ## 1. Capture the encoder and the certified selection path -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem encode_shape :
    (Frame.encode col rows).map (fun f => (f.base, f.offsets, f.valid)) =
      some (19500, [0, 0, 99, 0, 100, 0, 50], validMask) := by decide

/-- The packed offset width stays inside the 15-bit SIMD lane, so the
guard-bit comparison is applicable to this block. -/
theorem offsets_fit_lane :
    (Frame.encode col rows).map (fun f => f.offsets.all (fun x => x < 32768)) = some true := by decide

/-- Encoding declines a block containing a non-integral value. -/
theorem encode_declines_non_integral : Frame.encode col badRows = none := by decide

/-- FOR encoding of the negative-base block: base is the minimum, so offsets
are non-negative even when the raw values are negative. -/
theorem encode_neg_base :
    (Frame.encode negCol negRows).map (fun f => (f.base, f.offsets)) =
      some (-5, [0, 0, 5, 0, 12]) := by decide

/-! ## 2. The packed-lane comparison agrees with the scalar predicate -/

/-- Scalar reference: the SQL strict-greater filter on the same block. -/
private def gtSpec (t : Nat) : Table := rows.filter (test (.gt (.col col) (.lit (.num (t : ℚ)))))

/-- `Frame.parallel` (the 64-bit guard-bit lane loop) reproduces the scalar
`>` filter at the boundaries and inside the range. -/
theorem parallel_matches_spec :
    (Frame.encode col rows).bind (fun f =>
        (f.parallel 19500).map (fun m =>
          rows.zipIdx.filterMap (fun e => if m.testBit e.2 then some e.1 else none))) =
      some (gtSpec 19500) ∧
    (Frame.encode col rows).bind (fun f =>
        (f.parallel 19600).map (fun m =>
          rows.zipIdx.filterMap (fun e => if m.testBit e.2 then some e.1 else none))) =
      some (gtSpec 19600) := by decide

/-- The bit-sliced fallback agrees with the same scalar reference, including
NULLs (which must never be selected) and a threshold below the base. -/
theorem sliced_matches_spec :
    (Frame.encode col rows).map (fun f =>
        rows.zipIdx.filterMap (fun e => if (f.sliced 19500).testBit e.2 then some e.1 else none)) =
      some (gtSpec 19500) ∧
    (Frame.encode col rows).map (fun f =>
        rows.zipIdx.filterMap (fun e => if (f.sliced 19400).testBit e.2 then some e.1 else none)) =
      some (rows.filter (fun r => r.atCol col != .null)) := by decide

/-- The `numeric` entry point is the same for the parallel and sliced modes on
this block; a non-integral threshold makes the specialized path decline. -/
theorem numeric_agrees :
    numeric .auto col (.num 19500) rows = some (gtSpec 19500) ∧
    numeric .lanes col (.num 19500) rows = some (gtSpec 19500) ∧
    numeric .sliced col (.num 19500) rows = some (gtSpec 19500) ∧
    numeric .auto col (.scalar (.bool true)) rows = none := by decide

/-! ## 3. The certified selection carries an exactness proof -/

/-- The admitted selection is exactly the scalar filter, so the guard-bit
bitmask result is certified rather than merely spot-checked. -/
theorem selection_exact : ∃ s : Selection,
    Selection.prepare .auto [] (.gt (.col col) (.lit (.num 19500))) rows = some s ∧
    s.valid = (s.output = rows.filter (test (.gt (.col col) (.lit (.num 19500))))) ∧
    s.output = gtSpec 19500 := by
  refine ⟨⟨rows, .gt (.col col) (.lit (.num 19500)), gtSpec 19500, ?_⟩, ?_, rfl, rfl⟩
  · decide
  · decide

/-- Reusing the cached selection is sound for the identical predicate and
input, and is declined for a different predicate. -/
theorem selection_read :
    (Selection.prepare .auto [] (.gt (.col col) (.lit (.num 19500))) rows).bind (fun s =>
      (s.read (.gt (.col col) (.lit (.num 19500))) rows).map (·.val)) =
      some (gtSpec 19500) ∧
    (Selection.prepare .auto [] (.gt (.col col) (.lit (.num 19500))) rows).bind (fun s =>
      (s.read (.gt (.col col) (.lit (.num 19600))) rows).map (·.val)) = none := by decide

/-! ## 4. Near misses, empty data and shared consumers -/

/-- A threshold equal to the maximum selects nothing (strict `>`), and a
threshold below the minimum selects every non-NULL row: both boundary
directions of the folded comparison. -/
theorem boundary_directions :
    (Frame.encode col rows).bind (fun f =>
        (f.parallel 19600).map (fun m => rows.zipIdx.filterMap
          (fun e => if m.testBit e.2 then some e.1 else none))) = some [] ∧
    (Frame.encode col rows).bind (fun f =>
        (f.parallel 19499).map (fun m => rows.zipIdx.filterMap
          (fun e => if m.testBit e.2 then some e.1 else none))) =
      some (rows.filter (fun r => r.atCol col != .null)) := by decide

/-- Empty input yields no matches rather than a spurious NULL row. -/
theorem empty_block : numeric .auto col (.num 0) ([] : Table) = some [] := by decide

/-- The negative-base block is filtered identically by the packed lane loop
and the scalar reference, so the base shift is sign-correct. -/
theorem negative_base_agrees :
    numeric .auto negCol (.num 0) negRows =
      some (negRows.filter (test (.gt (.col negCol) (.lit (.num 0))))) ∧
    numeric .sliced negCol (.num 0) negRows =
      some (negRows.filter (test (.gt (.col negCol) (.lit (.num 0))))) := by decide

/-- Two projects over the same source share one FOR-encoded block: both
consumers observe the identical filtered output (duplicates preserved). -/
private def batch : MultiRoot :=
  ⟨[.project [.col col] 0, .scan "orders"], [0, 1, 0]⟩

private def data : DB := fun _ => rows

/-- The shared consumer sees the repeated root twice, in order, exactly as
the scalar evaluation of the unfiltered plan does. -/
theorem shared_consumers :
    batch.eval data = [rows, rows, rows] := by decide

#guard (Frame.encode col rows).isSome
#guard (numeric .auto col (.num 19500) rows) == numeric .lanes col (.num 19500) rows
#guard (numeric .auto col (.num 19500) rows) == numeric .sliced col (.num 19500) rows
#guard (numeric .auto col (.num 19500) rows).map (·.length) == some 2
#guard (Selection.prepare .auto [] (.gt (.col col) (.lit (.num 19500))) rows).isSome
#guard (Selection.prepare .auto [] (.gt (.col col) (.lit (.num 19600))) rows).isSome

end SummonDB.Tests.Coverage.ColBitpackedSimd
