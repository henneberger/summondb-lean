import SummonDB.Storage.Pruning.Ordering

namespace SummonDB.Storage

/-!
## Certified Run-Length Encoded (RLE) Columnar Execution

Covers `col.rle-exec`:
- `RleColumn := List (Cell × Nat)` with `expand`.
- `rleFilter`: evaluates a cell predicate once per run rather than once per row,
  preserving exact expanded order and multiplicity (`rleFilter_expand`).
- `rleCountNonNull` / `rleCountNull` / `rleLength`: compressed aggregation directly
  on run lengths without expanding (`rleCountNonNull_eq`, `rleLength_eq`).
- `rleEncode`: lossless run-length encoder (`rleEncode_expand`).
-/

abbrev RleRun := Cell × Nat
abbrev RleColumn := List RleRun

/-- Expand an RLE column to its logical flat list of `Cell` values. -/
def RleColumn.expand (runs : RleColumn) : List Cell :=
  runs.flatMap fun (v, n) => List.replicate n v

/-- Total logical row count computed directly from run lengths. -/
def RleColumn.logicalLength (runs : RleColumn) : Nat :=
  runs.foldl (fun acc (_, n) => acc + n) 0

/-- Compressed filter: evaluates `f` once per run instead of once per row. -/
def RleColumn.rleFilter (f : Cell → Bool) (runs : RleColumn) : RleColumn :=
  runs.filter fun (v, _) => f v

/-- Compressed non-NULL count computed directly from run headers. -/
def RleColumn.countNonNull (runs : RleColumn) : Nat :=
  runs.foldl (fun acc (v, n) => if v == .null then acc else acc + n) 0

/-- Compressed NULL count computed directly from run headers. -/
def RleColumn.countNull (runs : RleColumn) : Nat :=
  runs.foldl (fun acc (v, n) => if v == .null then acc + n else acc) 0

theorem RleColumn.rleFilter_expand (f : Cell → Bool) (runs : RleColumn) :
    (runs.rleFilter f).expand = runs.expand.filter f := by
  induction runs with
  | nil => rfl
  | cons run rest ih =>
    rcases run with ⟨v, n⟩
    simp only [rleFilter, expand, List.filter_cons, List.flatMap_cons, List.filter_append] at ih ⊢
    cases hf : f v with
    | true =>
      simp only [↓reduceIte, List.flatMap_cons, List.filter_replicate, hf, ih]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.filter_replicate, hf, List.nil_append, ih]

private theorem RleColumn.logicalLength_foldl (acc : Nat) (runs : RleColumn) :
    runs.foldl (fun a (_, n) => a + n) acc = acc + runs.expand.length := by
  induction runs generalizing acc with
  | nil => simp [expand]
  | cons run rest ih =>
    rcases run with ⟨v, n⟩
    rw [List.foldl_cons]
    dsimp only
    rw [ih (acc + n)]
    simp only [expand, List.flatMap_cons, List.length_append, List.length_replicate, Nat.add_assoc]

theorem RleColumn.logicalLength_eq (runs : RleColumn) :
    runs.logicalLength = runs.expand.length := by
  unfold logicalLength
  simpa using logicalLength_foldl 0 runs

private theorem RleColumn.countNonNull_foldl (acc : Nat) (runs : RleColumn) :
    runs.foldl (fun a (v, n) => if v == .null then a else a + n) acc =
      acc + runs.expand.countP (· != .null) := by
  induction runs generalizing acc with
  | nil => simp [expand]
  | cons run rest ih =>
    rcases run with ⟨v, n⟩
    rw [List.foldl_cons]
    dsimp only
    by_cases hnull : v = .null
    · have hb : (v == .null) = true := beq_iff_eq.mpr hnull
      rw [hb, if_pos rfl, ih acc]
      simp [expand, hnull]
    · have hb : (v == .null) = false := beq_false_of_ne hnull
      rw [hb, if_neg (by decide), ih (acc + n)]
      have hne : (v != .null) = true := bne_iff_ne.mpr hnull
      simp only [expand, List.flatMap_cons, List.countP_append, List.countP_replicate, hne,
        ↓reduceIte, Nat.add_assoc]

theorem RleColumn.countNonNull_eq (runs : RleColumn) :
    runs.countNonNull = runs.expand.countP (· != .null) := by
  unfold countNonNull
  simpa using countNonNull_foldl 0 runs

private theorem RleColumn.countNull_foldl (acc : Nat) (runs : RleColumn) :
    runs.foldl (fun a (v, n) => if v == .null then a + n else a) acc =
      acc + runs.expand.countP (· == .null) := by
  induction runs generalizing acc with
  | nil => simp [expand]
  | cons run rest ih =>
    rcases run with ⟨v, n⟩
    rw [List.foldl_cons]
    dsimp only
    by_cases hnull : v = .null
    · have hb : (v == .null) = true := beq_iff_eq.mpr hnull
      rw [hb, if_pos rfl, ih (acc + n)]
      simp only [expand, List.flatMap_cons, List.countP_append, List.countP_replicate, hb,
        ↓reduceIte, Nat.add_assoc]
    · have hb : (v == .null) = false := beq_false_of_ne hnull
      rw [hb, if_neg (by decide), ih acc]
      simp only [expand, List.flatMap_cons, List.countP_append, List.countP_replicate, hb,
        Bool.false_eq_true, ↓reduceIte, Nat.zero_add]

theorem RleColumn.countNull_eq (runs : RleColumn) :
    runs.countNull = runs.expand.countP (· == .null) := by
  unfold countNull
  simpa using countNull_foldl 0 runs

/-- Lossless run-length encoder combining adjacent equal cells. -/
def RleColumn.encode : List Cell → RleColumn
  | [] => []
  | c :: cs =>
    match encode cs with
    | (v, n) :: rest => if c == v then (v, n + 1) :: rest else (c, 1) :: (v, n) :: rest
    | [] => [(c, 1)]

theorem RleColumn.encode_expand (cells : List Cell) :
    (RleColumn.encode cells).expand = cells := by
  induction cells with
  | nil => rfl
  | cons c cs ih =>
    simp only [encode]
    cases he : encode cs with
    | nil =>
      rw [he] at ih
      simp [expand] at ih ⊢
      exact ih
    | cons hd tl =>
      rcases hd with ⟨v, n⟩
      rw [he] at ih
      by_cases hcv : c = v
      · subst hcv
        simp only [beq_self_eq_true, ↓reduceIte, expand, List.flatMap_cons,
          List.replicate_succ, List.cons_append] at ih ⊢
        exact congrArg (c :: ·) ih
      · simp only [beq_iff_eq, hcv, ↓reduceIte, expand, List.flatMap_cons,
          List.replicate_one, List.cons_append, List.nil_append] at ih ⊢
        exact congrArg (c :: ·) ih

end SummonDB.Storage
