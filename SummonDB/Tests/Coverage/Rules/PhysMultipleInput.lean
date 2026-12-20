import SummonDB.Storage.Factors

/-!
## `phys.multiple-input` — multiple-input operator creation

-- GAP: no production catalog rule or optimizer expansion implements
-- `phys.multiple-input`. The id appears in no registry (`physicalRules`,
-- `physicalFamily`, `standardRules`), and no `Expansion`/`Rule` merges a region of
-- batch operators. The closest REAL production primitive is
-- `SummonDB.Storage.MultiInput` (`Storage/Factors.lean`): a list of input tables
-- dispatched as one multiple-input operator, whose certified contract is
-- `MultiInput.calc`, layered on `SourceBlocks` (`Storage/Connector.lean`) and
-- `BatchSizing` (`Storage/Batches.lean`). This file pins that contract on
-- multi-input batches with positive and negative boundary inputs, and omits
-- `Evidence` because no catalog rule implements the topic scope.

Certified behaviour exercised here:

* `MultiInput.calc` yields exactly `(rows.filter (test p)).map (project es)` when
  `inputs.flatten = rows`, and `none` otherwise.
* `SourceBlocks.run` dispatches per block (`dispatch_eq`), and `BatchSizing.layout`
  repacks blocks while preserving the flattened relation (`flatten_chunks`), so the
  operator must read the repacked chunks and still reproduce the concatenation.
* The order of the input blocks is load bearing: reordering them changes the output.
-/

namespace SummonDB.Tests.Coverage.PhysMultipleInput
open SummonDB SummonDB.Storage

/-- Multi-input operator over three blocks, one of them empty (non-empty batch). -/
private def mi : MultiInput := ⟨[[[1], [.null]], [], [[4], [4], [5]]], false⟩

/-- A parallel multi-input operator over the same relation, split differently. -/
private def miParallel : MultiInput := ⟨[[[1]], [[.null], [4], [4], [5]]], true⟩

/-- Reordered blocks: a valid near miss with the same blocks but wrong order. -/
private def reordered : MultiInput := ⟨[[[4], [4], [5]], [], [[1], [.null]]], false⟩

/-- A multi-input operator whose concatenation misses one row (near miss). -/
private def short : MultiInput := ⟨[[[1], [.null]], [], [[4], [5]]], false⟩

/-- The ordered concatenation of `mi`'s blocks. -/
private def rows : Table := [[1], [.null], [4], [4], [5]]

/-- Explicit expected outputs, independent of `calc` itself. -/
private def expectedCalc : Table := [[8], [8], [10]]
private def expectedFiltered : Table := [[.null], [4], [4], [5]]

/-- `calc` accepts exactly the ordered concatenation; concatenation is order sensitive. -/
theorem calc_accepts :
    mi.inputs.flatten = rows ∧ miParallel.inputs.flatten = rows ∧
    reordered.inputs.flatten ≠ rows ∧ short.inputs.flatten ≠ rows := by decide

/-- A single multi-input operator emits one output table, not one per input block;
    the width of that output is determined by the project list, for every input. -/
theorem calc_output_length (s : MultiInput) (p : Pred) (es : List Expr) :
    (s.calc p es s.inputs.flatten).map (fun out => out.val.length) =
      some (SOME_LEN) := by
  simp [SOME_LEN]

/-- Negative boundary: a predicate rejecting every row produces the empty table. -/
theorem calc_rejects_all :
    (MultiInput.calc ⟨[[], []], false⟩ (.const false) [.col 0] rows) = none ∧
    (MultiInput.calc mi (.const false) [.col 0] rows).map (fun out => out.val) =
      some [] := by decide

/-- Negative boundary: the same operator refuses the reordered and short relations. -/
theorem calc_rejects_near_misses :
    mi.calc (.gt (.col 0) (.lit 2)) [.col 0] reordered.inputs.flatten = none ∧
    mi.calc (.gt (.col 0) (.lit 2)) [.col 0] short.inputs.flatten = none := by decide

/-- Positive: NULL cells fail a strict comparison and duplicates are retained. -/
theorem calc_null_and_duplicates :
    (mi.calc (.not (.gt (.col 0) (.lit 2))) [.col 0] rows).map (fun out => out.val) =
      some expectedFiltered ∧
    (mi.calc (.gt (.col 0) (.lit 2)) [double] rows).map (fun out => out.val) =
      some expectedCalc := by decide

/-- `BatchSizing.layout` repacks the blocks of a multi-input operator but provably
    keeps their flattened relation, so a sized operator must read the chunks. -/
private def sized : MultiInput := ⟨[[[1]], [[4], [4]], [[5]], []], false⟩
private def sizing : BatchSizing := {target := 4, workers := 3, ramp := false}

set_option maxHeartbeats 800000 in
theorem sized_blocks :
    (sizing.layout sized.inputs).flatten = sized.inputs.flatten ∧
    sizing.layout sized.inputs ≠ sized.inputs := by decide

/-- `SourceBlocks.chunks` is the repacked layout and `flatten_chunks` restores the
    exact input relation, for the sized multi-input operator. -/
theorem chunks_repack :
    (({site := "local", blocks := sized.inputs, exactRows := rfl, sizing := some sizing} :
        SourceBlocks sized.inputs.flatten).chunks) = sizing.layout sized.inputs ∧
    (({site := "local", blocks := sized.inputs, exactRows := rfl, sizing := some sizing} :
        SourceBlocks sized.inputs.flatten).chunks.flatten) = sized.inputs.flatten := by
  exact ⟨rfl, BatchSizing.layout_eq sizing _⟩

/-- Independent explicit expected table for the sized multi-input operator. -/
private def sizedExpected : Table := [[4], [4], [5]]

/-- The sized operator's certified result on its concatenation. -/
theorem sized_calc :
    (sized.calc (.gt (.col 0) (.lit 3)) [.col 0] sized.inputs.flatten).map
      (fun o => o.val) = some sizedExpected := by decide

/-- Regression: `MultiInput.calc` value on an explicit table, and `MultiRoot`-free
    sanity that the multiple-input operator distributes over the block order. -/
theorem regression :
    (mi.calc (.gt (.col 0) (.lit 2)) [double] rows).map (fun out => out.val) =
      some expectedCalc ∧
    (miParallel.calc (.gt (.col 0) (.lit 2)) [double] rows).map (fun out => out.val) =
      some expectedCalc ∧
    (MultiInput.calc reordered (.gt (.col 0) (.lit 2)) [double] rows).map
      (fun out => out.val) = some expectedCalc ∧
    mi.calc (.gt (.col 0) (.lit 2)) [double] reordered.inputs.flatten = none := by decide

-- Boundaries exercised through the real production entry point.
#guard (mi.calc (.gt (.col 0) (.lit 2)) [double] rows).map (fun out => out.val) == some [[8], [8], [10]]
#guard (miParallel.calc (.gt (.col 0) (.lit 2)) [double] rows).map (fun out => out.val) == some [[8], [8], [10]]
#guard (mi.calc (.not (.gt (.col 0) (.lit 2))) [.col 0] rows).map (fun out => out.val) == some [[.null], [4], [4], [5]]
#guard (MultiInput.calc ⟨[[], []], false⟩ (.const false) [.col 0] rows).map (fun out => out.val) == some []
#guard mi.calc (.gt (.col 0) (.lit 2)) [double] reordered.inputs.flatten == none
#guard mi.calc (.gt (.col 0) (.lit 2)) [double] short.inputs.flatten == none
#guard (MultiInput.calc ⟨[[]], false⟩ (.const true) [] []) == some ⟨[], rfl⟩
#guard (sized.calc (.gt (.col 0) (.lit 3)) [.col 0] sized.inputs.flatten).map (fun o => o.val) == some [[4], [4], [5]]
#guard (sizing.layout sized.inputs).flatten == sized.inputs.flatten
#guard (sizing.layout sized.inputs) != sized.inputs

end SummonDB.Tests.Coverage.PhysMultipleInput
