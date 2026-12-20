import SummonDB.Optimizer
import SummonDB.Storage.Columnar.Batch
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.ColQueryConditionCache
open DAG Verification

private def rows1 : Table := [[42,"paid"],[42,"open"],[7,"paid"],[.null,"paid"]]
private def rows2 : Table := [[7,"open"],[.null,.null]]
private def rows3 : Table := []

private def granule1 : ColumnarBatch := ColumnarBatch.ofRows rows1 2 [0,1]
private def granule2 : ColumnarBatch := ColumnarBatch.ofRows rows2 2 [0,1]
private def granule3 : ColumnarBatch := ColumnarBatch.ofRows rows3 2 [0,1]

private def cond : Pred :=
  .and (.eq (.col 0) (.lit 42)) (.eq (.col 1) (.lit "paid"))

/-- Independent oracle for the 1-bit-per-granule query condition bitmap. -/
private def bits (gs : List ColumnarBatch) (p : Pred) : List Bool :=
  gs.map fun g => ((List.range g.rowCount).any fun i => g.testAt i p)

private def hitsFromBits (gs : List ColumnarBatch) (bm : List Bool) : Table :=
  (gs.zip bm).flatMap fun (g, bit) =>
    if bit then ((List.range g.rowCount).filter fun i => g.testAt i cond).map g.reconstructRow
    else []

private def expected : Table := [[42,"paid"]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem cache_bits_sound :
    (∀ (g : ColumnarBatch) (hs : g.Valid) (p : Pred) (i : Nat), i < g.rowCount →
      g.testAt i p = test p (g.reconstructRow i)) ∧
    (∀ (g : ColumnarBatch) (hs : g.Valid) (p : Pred) (i : Nat), i < g.rowCount →
      (List.range g.rowCount).any (fun j => g.testAt j p) = true →
        ∃ j, j < g.rowCount ∧ g.testAt j p = true) ∧
    (∀ (g : ColumnarBatch) (hs : g.Valid) (p : Pred),
      ((List.range g.rowCount).any fun j => g.testAt j p) = false →
      g.toRows.filter (test p) = []) := by
  refine ⟨fun g hs p i _ => ColumnarBatch.testAt_eq_test_reconstructRow hs.1 i p, ?_, ?_⟩
  · intro g hs p i h
    exact List.any_eq_true.mp h |>.imp fun j hj => hj
  · intro g hs p h
    rw [← ColumnarBatch.testAt_eq_test_reconstructRow hs.1]
    cases hh : ((List.range g.rowCount).any fun j => g.testAt j p) with
    | false =>
      rw [List.any_eq_false] at hh
      apply List.eq_nil_of_forall_not_mem
      intro r hr
      simp only [Membership.mem, List.mem_iff] at hr
      obtain ⟨i, hi, rfl⟩ := hr
      have : g.testAt i p = false := by
        have := hh i hi
        simpa using this
      simp [test]
    | true => simp [h]

private def bm := bits [granule1, granule2, granule3] cond

theorem bits_value : bm = [true, false, false] := by decide

theorem cache_filters_equal : hitsFromBits [granule1, granule2, granule3] bm = expected := by
  decide

theorem cache_skips_empty : hitsFromBits [granule1, granule2, granule3] bm =
    granule1.toRows.filter (test cond) := by
  decide

private def check_shape : Bool :=
  bm == [true, false, false] &&
    hitsFromBits [granule1, granule2, granule3] bm == [[42, "paid"]] &&
    (granule2.toRows.filter (test cond)).isEmpty &&
    (granule3.toRows.filter (test cond)).isEmpty

#guard check_shape
#guard (bits [granule1, granule2, granule3] (.gt (.col 0) (.lit 100))) == [false, false, false]
#guard hitsFromBits [granule1,granule2,granule3] (bits [granule1,granule2,granule3] (.gt (.col 0) (.lit 100))) == []

end SummonDB.Tests.Coverage.ColQueryConditionCache
