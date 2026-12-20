import SummonDB.Physical.Aggregate.Streaming
import SummonDB.Storage.Partition
import SummonDB.Storage.RowIds
import SummonDB.Storage.Columnar.Capability
import SummonDB.Storage.Encoding.Dictionary
import SummonDB.Storage.Encoding.RLE
import SummonDB.Storage.Summaries.MetadataAgg
import SummonDB.Storage.Summaries.Bitmap
import SummonDB.DAG.Core

namespace SummonDB.Storage
open DAG

abbrev BitmapLookup (rows : Table) :=
  (p : Pred) → Option { mask : RowBitmap // mask = bitmapOfPred p rows }

def lookupMask {rows : Table} (index : BitmapLookup rows) (p : Pred) :
    Option { mask : RowBitmap // mask = bitmapOfPred p rows } :=
  match index p with
  | some hit => some hit
  | none => match p with
    | .and a b => do
      let l ← lookupMask index a
      let r ← lookupMask index b
      return ⟨bitmapAnd l.val r.val, by rw [l.property, r.property, bitmapAnd_ofPred]⟩
    | .or a b => do
      let l ← lookupMask index a
      let r ← lookupMask index b
      return ⟨bitmapOr l.val r.val, by rw [l.property, r.property, bitmapOr_ofPred]⟩
    | _ => none

def unaryRows (cells : List Cell) : Table := cells.map (fun c => [c])

inductive FilterAccess (rows : Table) where
  | partialKey (idx : PartialIndex rows)
  | partitions (ps : List Partition) (covers : ps.flatMap (·.summary.rows) = rows)
  | postings (pages : List PostingPage) (covers : pages.flatMap PostingPage.rows = rows)
  | dictionary (dc : DictColumn) (valid : dc.ValidCodes) (covers : unaryRows dc.decodeAll = rows)
  | runs (rs : RleColumn) (covers : unaryRows (RleColumn.expand rs) = rows)
  | indexed (lookup : BitmapLookup rows)
  | live (base : Table) (deleted : RowBitmap) (lookup : BitmapLookup base)
      (covers : applyBitmap (bitmapNot deleted) base = rows)

def FilterAccess.selectRows {rows : Table} (a : FilterAccess rows) (p : Pred) : Table :=
  match a with
  | .partialKey idx => match idx.probe p with
    | some hit => hit.val
    | none => rows.filter (test p)
  | .partitions ps _ => ps.flatMap (·.scan p)
  | .postings pages _ => pages.flatMap (·.scan p)
  | .dictionary dc _ _ => applyBitmap (dc.filterMask (fun c => test p [c])) rows
  | .runs rs _ => unaryRows (RleColumn.expand (RleColumn.rleFilter (fun c => test p [c]) rs))
  | .indexed lookup =>
    match lookupMask lookup p with
    | some mask => applyBitmap mask.val rows
    | none => rows.filter (test p)
  | .live base deleted lookup _ =>
    let mask := ((lookupMask lookup p).map (·.val)).getD (bitmapOfPred p base)
    applyBitmap (bitmapAndNot mask deleted) base

theorem FilterAccess.correct {rows : Table} (a : FilterAccess rows) (p : Pred) :
    a.selectRows p = rows.filter (test p) := by
  cases a with
  | partialKey idx =>
    simp only [selectRows]
    split
    · next hit _ => exact hit.property
    · rfl
  | partitions ps covers =>
    subst rows
    simp only [selectRows, Partition.scan_correct, List.filter_flatMap]
  | postings pages covers =>
    subst rows
    simp only [selectRows, PostingPage.scan_correct, List.filter_flatMap]
  | dictionary dc valid covers =>
    subst rows
    simp only [selectRows, DictColumn.filterMask_eq_map _ _ valid]
    rw [← applyBitmap_ofPred]
    simp [bitmapOfPred, unaryRows, Function.comp_def]
  | runs rs covers =>
    subst rows
    simp [selectRows, RleColumn.rleFilter_expand, unaryRows, List.filter_map, Function.comp_def]
  | indexed lookup =>
    simp only [selectRows]
    split
    · next mask _ => rw [mask.property, applyBitmap_ofPred]
    · rfl
  | live base deleted lookup covers =>
    subst rows
    simp only [selectRows]
    cases lookupMask lookup p with
    | none => exact deleteVectorPush_eq _ _ _
    | some mask =>
      simpa [mask.property] using deleteVectorPush_eq deleted p base

private theorem maskCount (rows : Table) (p : Pred) :
    popcount (bitmapOfPred p rows) = (rows.filter (test p)).length := by
  rw [popcount_eq_applyBitmap_length _ rows (by simp [bitmapOfPred]), applyBitmap_ofPred]

def countIndexed {rows : Table} (index : BitmapLookup rows) (p : Pred) :
    Option { n : Nat // n = (rows.filter (test p)).length } :=
  match p with
  | .or a b => do
    let l ← lookupMask index a
    let r ← lookupMask index b
    return ⟨popcount l.val + popcount r.val - popcount (bitmapAnd l.val r.val), by
      have h := popcount_inclusion_exclusion l.val r.val (by
        rw [l.property, r.property]; simp [bitmapOfPred])
      rw [← h, Nat.add_sub_cancel, l.property, r.property, bitmapOr_ofPred, maskCount]⟩
  | pred => do
    let m ← lookupMask index pred
    return ⟨popcount m.val, by rw [m.property, maskCount]⟩

def FilterAccess.countWhere {rows : Table} (access : FilterAccess rows) (p : Pred) :
    Option { n : Nat // n = (rows.filter (test p)).length } :=
  match access with
  | .postings pages covers =>
    some ⟨(pages.map (·.count p)).sum, by rw [countPages, covers]⟩
  | .dictionary dc valid covers =>
    some ⟨popcount (dc.filterMask (fun c => test p [c])), by
      rw [← maskCount, ← covers, DictColumn.filterMask_eq_map _ _ valid]
      simp [unaryRows, bitmapOfPred, Function.comp_def]⟩
  | .runs rs covers =>
    some ⟨RleColumn.logicalLength (RleColumn.rleFilter (fun c => test p [c]) rs), by
      rw [← covers, RleColumn.logicalLength_eq, RleColumn.rleFilter_expand]
      simp [unaryRows, List.filter_map, Function.comp_def]⟩
  | .indexed lookup => countIndexed lookup p
  | .live .. | .partialKey .. | .partitions .. => none

def countFromIndex (encoded : (t : Table) → Option (FilterAccess t)) (spec : Grouping)
    (rows : Table) : Option { t : Table // t = spec.run rows } :=
  match spec with
  | ⟨[], none, [⟨.count, false, p, []⟩]⟩ => do
    let access ← encoded rows
    let n ← access.countWhere p
    return ⟨[[.num n.val]], by
      rw [n.property]
      simp [Grouping.run, project, AggCall.run, orderRows, Aggregate.eval, count]⟩
  | _ => none

abbrev CountsProvider :=
  (rows : Table) → (col : Nat) → Option {ss : List Segment //
    concatSegments ss = rows ∧ ∀ s ∈ ss, s.ValidCountsAt col}

def metadataAggregate (provider : CountsProvider) (spec : Grouping) (rows : Table) : Table :=
  match spec with
  | ⟨[], none, [⟨.count, false, .const true, []⟩]⟩ =>
    match provider rows 0 with
    | some ss => [[.num ((metaCountStar 0 ss.val).getD 0)]]
    | none => spec.run rows
  | ⟨[], none, [⟨.countExpr (.col i), false, .const true, []⟩]⟩ =>
    match provider rows i with
    | some ss => [[.num ((metaCountNonNull i ss.val).getD 0)]]
    | none => spec.run rows
  | _ => Physical.execGrouping .streamAgg spec rows

theorem metadataAggregate_correct (provider : CountsProvider) (spec : Grouping) (rows : Table) :
    metadataAggregate provider spec rows = spec.run rows := by
  unfold metadataAggregate
  split
  · split
    · next ss _ =>
      rw [metaCountStar_eq _ _ ss.property.2, ss.property.1]
      simp [Grouping.run, project, AggCall.run, orderRows, test, Pred.eval, Truth.accept,
        Aggregate.eval, count]
    · rfl
  · split
    · next ss _ =>
      rw [metaCountNonNull_eq _ _ ss.property.2, ss.property.1]
      simp [Grouping.run, project, AggCall.run, orderRows, test, Pred.eval, Truth.accept,
        Aggregate.eval, count, present, Expr.eval, List.countP_eq_length_filter]
    · rfl
  · exact Physical.execGrouping_correct _ _ _
end SummonDB.Storage
