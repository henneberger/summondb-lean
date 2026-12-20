import SummonDB.Storage.Pruning.Ordering

namespace SummonDB.Storage

/-!
## Certified Bitmap Index, Candidate-List Algebra, and Delete-Vector Pushdown

Covers `col.bitmap-index`, `col.delete-vector-push`, `col.candidate-list-algebra`,
`col.and-restriction-pushdown`, `col.count-inclusion-exclusion`, and `col.fts-mvcc-segments`:
- Aligned `RowBitmap := List Bool` with order-preserving row selection `applyBitmap`.
- Exact correspondence between `bitmapAnd` / `bitmapOr` / `bitmapNot` and relational
  filtering (`applyBitmap_ofPred`, `bitmapAnd_ofPred`, `bitmapOr_ofPred`).
- Certified delete-vector / live-docs tombstone pushdown (`deleteVectorPush_eq`).
- Inclusion-exclusion count law (`popcount_inclusion_exclusion`).
-/

abbrev RowBitmap := List Bool

/-- Evaluate predicate `p` into a row-aligned selection bitmap. -/
def bitmapOfPred (p : Pred) (rows : Table) : RowBitmap :=
  rows.map (test p)

/-- Bitwise conjunction of two aligned row bitmaps. -/
def bitmapAnd (a b : RowBitmap) : RowBitmap :=
  List.zipWith (· && ·) a b

/-- Bitwise disjunction of two aligned row bitmaps. -/
def bitmapOr (a b : RowBitmap) : RowBitmap :=
  List.zipWith (· || ·) a b

/-- Bitwise complement of a row bitmap. -/
def bitmapNot (a : RowBitmap) : RowBitmap :=
  a.map (!·)

/-- Bitwise difference `a ∧ ¬b` (e.g. candidate rows minus deleted tombstones). -/
def bitmapAndNot (a b : RowBitmap) : RowBitmap :=
  List.zipWith (fun x y => x && !y) a b

/-- Number of selected rows in a bitmap. -/
def popcount (bm : RowBitmap) : Nat :=
  bm.countP id

/-- Materialize rows selected by an aligned `RowBitmap`, preserving exact row order. -/
def applyBitmap : RowBitmap → Table → Table
  | [], _ => []
  | _, [] => []
  | true :: bs, r :: rs => r :: applyBitmap bs rs
  | false :: bs, _ :: rs => applyBitmap bs rs

/-- Extract stable 0-based row positions selected by a `RowBitmap`. -/
def bitmapRowIds (bm : RowBitmap) : List Nat :=
  bm.zipIdx.filterMap fun (b, i) => if b then some i else none

theorem applyBitmap_ofPred (p : Pred) (rows : Table) :
    applyBitmap (bitmapOfPred p rows) rows = rows.filter (test p) := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    simp only [bitmapOfPred, List.map_cons, List.filter_cons]
    cases hp : test p r with
    | true => exact congrArg (r :: ·) ih
    | false => exact ih

theorem bitmapAnd_ofPred (p q : Pred) (rows : Table) :
    bitmapAnd (bitmapOfPred p rows) (bitmapOfPred q rows) =
      bitmapOfPred (.and p q) rows := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    simp only [bitmapAnd, bitmapOfPred, List.map_cons, List.zipWith_cons_cons, test_and]
    exact congrArg _ ih

theorem bitmapOr_ofPred (p q : Pred) (rows : Table) :
    bitmapOr (bitmapOfPred p rows) (bitmapOfPred q rows) =
      bitmapOfPred (.or p q) rows := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    simp only [bitmapOr, bitmapOfPred, List.map_cons, List.zipWith_cons_cons, test_or]
    exact congrArg _ ih

theorem applyBitmap_and_ofPred (live : RowBitmap) (p : Pred) (rows : Table) :
    applyBitmap (bitmapAnd live (bitmapOfPred p rows)) rows =
      (applyBitmap live rows).filter (test p) := by
  induction live generalizing rows with
  | nil => cases rows <;> rfl
  | cons b bs ih =>
    cases rows with
    | nil => simp [bitmapAnd, bitmapOfPred, applyBitmap]
    | cons r rs =>
      simp only [bitmapAnd, bitmapOfPred, List.map_cons, List.zipWith_cons_cons]
      cases b with
      | false =>
        simp only [Bool.false_and, applyBitmap]
        exact ih rs
      | true =>
        simp only [Bool.true_and, applyBitmap, List.filter_cons]
        cases hp : test p r with
        | true =>
          simp only [applyBitmap, hp, ↓reduceIte]
          exact congrArg (r :: ·) (ih rs)
        | false =>
          simp only [applyBitmap, hp, Bool.false_eq_true, ↓reduceIte]
          exact ih rs

/-- Certified delete-vector / tombstone pushdown: evaluating predicate `p` intersected
with live-docs (`¬deleted`) equals filtering the live rows by `p`. -/
theorem deleteVectorPush_eq (deleted : RowBitmap) (p : Pred) (rows : Table) :
    applyBitmap (bitmapAndNot (bitmapOfPred p rows) deleted) rows =
      (applyBitmap (bitmapNot deleted) rows).filter (test p) := by
  induction deleted generalizing rows with
  | nil => cases rows <;> rfl
  | cons d ds ih =>
    cases rows with
    | nil => simp [bitmapAndNot, bitmapNot, bitmapOfPred, applyBitmap]
    | cons r rs =>
      simp only [bitmapAndNot, bitmapNot, bitmapOfPred, List.map_cons, List.zipWith_cons_cons]
      cases d with
      | true =>
        simp only [Bool.not_true, Bool.and_false, applyBitmap]
        exact ih rs
      | false =>
        simp only [Bool.not_false, Bool.and_true, applyBitmap, List.filter_cons]
        cases hp : test p r with
        | true =>
          simp only [applyBitmap, hp, ↓reduceIte]
          exact congrArg (r :: ·) (ih rs)
        | false =>
          simp only [applyBitmap, hp, Bool.false_eq_true, ↓reduceIte]
          exact ih rs

/-- `popcount` of an aligned bitmap equals the length of `applyBitmap`. -/
theorem popcount_eq_applyBitmap_length (bm : RowBitmap) (rows : Table)
    (hlen : bm.length = rows.length) :
    popcount bm = (applyBitmap bm rows).length := by
  induction bm generalizing rows with
  | nil => cases rows <;> rfl
  | cons b bs ih =>
    cases rows with
    | nil => simp at hlen
    | cons r rs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      cases b with
      | true =>
        simp only [popcount, List.countP_cons, id_eq, ↓reduceIte, applyBitmap, List.length_cons]
        have hih := ih rs hlen
        unfold popcount at hih
        rw [hih]
      | false =>
        simp only [popcount, List.countP_cons, id_eq, Bool.false_eq_true, ↓reduceIte, applyBitmap]
        exact ih rs hlen

/-- Certified inclusion-exclusion count law for aligned bitmaps (`col.count-inclusion-exclusion`):
`|A ∪ B| + |A ∩ B| = |A| + |B|`. -/
theorem popcount_inclusion_exclusion (a b : RowBitmap) (hlen : a.length = b.length) :
    popcount (bitmapOr a b) + popcount (bitmapAnd a b) = popcount a + popcount b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases b with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have hrec := ih ys hlen
      simp only [popcount, bitmapOr, bitmapAnd, List.zipWith_cons_cons, List.countP_cons, id_eq] at hrec ⊢
      cases x <;> cases y <;> simp <;> omega

end SummonDB.Storage
