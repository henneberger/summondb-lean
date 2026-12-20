import Std.Data.HashMap
import SummonDB.Rules.Graph.CountLimit

namespace SummonDB.Rules.Graph.Postings
open SummonDB.DAG

/-! Build read-only indexes for literal graph fragments. A bucket retains row
order and multiplicity. SQL equality never probes the NULL bucket. -/

private def index {α : Type} (key : α → Cell) (xs : List α) : Std.HashMap Cell (List α) :=
  xs.foldr (fun a m => m.insert (key a) (a :: m.getD (key a) [])) ∅

private theorem index_lookup {α : Type} (key : α → Cell) (xs : List α) (k : Cell) :
    (index key xs).getD k [] = xs.filter (fun a => key a == k) := by
  haveI : LawfulHashable Cell := ⟨fun _ _ h => by rw [eq_of_beq h]⟩
  unfold index
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.foldr_cons, Std.HashMap.getD_insert, List.filter_cons]
    by_cases h : key a = k <;> simp [h, ih]

private def seek (idx : Std.HashMap Cell Table) (v : Cell) :=
  if v == .null then [] else idx.getD v []

theorem seek_eq (col : Nat) (xs : Table) (v : Cell) :
    seek (index (fun x => Row.atCol x col) xs) v =
      xs.filter (test (.eq (.col col) (.lit v))) := by
  unfold seek
  rw [index_lookup]
  split
  · next h =>
    have hv := eq_of_beq h
    simp [hv, test, Pred.eval, Expr.eval, Cell.sqlEq, Truth.accept]
  · next h =>
    apply List.filter_congr
    intro a _
    by_cases hnull : Row.atCol a col = .null
    · simp [hnull, test, Pred.eval, Expr.eval, Cell.sqlEq, Truth.accept,
        Ne.symm (show v ≠ .null by simpa using h)]
    · apply Bool.eq_iff_iff.mpr
      simp [hnull, test, Pred.eval, Expr.eval, Cell.sqlEq, Truth.accept,
        show v ≠ .null by simpa using h]

def idSeek : Expansion where
  apply g n := match n with
    | .filter (.eq (.col 0) (.lit v)) i =>
      match prior g i with
      | .values s xs =>
        if v != .null && !xs.isEmpty then
          .keep (.values s (seek (index (fun x => Row.atCol x 0) xs) v))
        else .keep n
      | _ => .keep n
    | _ => .keep n
  sound := by
    intro db g n
    split
    · next v i =>
      split
      · next s xs hi =>
        split
        · simp only [Replacement.result, Replacement.keep, List.cons_append, List.nil_append,
            tables_cons, Node.exec, seek_eq]
          rw [← prior_exec db g i, hi]
          rfl
        · rfl
      · rfl
    · rfl

/-- Choose a label or ID anchor by posting count, then check the other predicate
only on the selected bucket. -/
private def anchorRows (c : Nat) (id label : Cell) (xs : Table) : Table :=
  let byId := seek (index (fun x => Row.atCol x 0) xs) id
  let byLabel := seek (index (fun x => Row.atCol x c) xs) label
  if byId.length ≤ byLabel.length then byId.filter (test (.eq (.col c) (.lit label)))
  else byLabel.filter (test (.eq (.col 0) (.lit id)))

private theorem anchorRows_eq (c : Nat) (id label : Cell) (xs : Table) :
    anchorRows c id label xs =
      xs.filter (test (.and (.eq (.col 0) (.lit id)) (.eq (.col c) (.lit label)))) := by
  simp only [anchorRows, seek_eq]
  split <;> rw [List.filter_filter] <;> apply List.filter_congr <;>
    intro a _ <;> simp [test_and, Bool.and_comm]

def anchor : Expansion where
  apply g n := match n with
    | .filter (.and (.eq (.col 0) (.lit id)) (.eq (.col c) (.lit label))) i =>
      match prior g i with
      | .values s xs =>
        if c > 0 && id != .null && label != .null then .keep (.values s (anchorRows c id label xs))
        else .keep n
      | _ => .keep n
    | _ => .keep n
  sound := by
    intro db g n
    split
    · next id c label i =>
      split
      · next s xs hi =>
        split
        · simp only [Replacement.result, Replacement.keep, List.cons_append, List.nil_append,
            tables_cons, Node.exec, anchorRows_eq]
          rw [← prior_exec db g i, hi]
          rfl
        · rfl
      · rfl
    · rfl

/-- Join two posting lists by occurrence number. Unlike row deduplication, this
retains identical parallel edges and removes just a double hit on the same row. -/
private def mergePostings (xs : Table) (a b : Nat) (x y : Cell) : Table :=
  let left := index (fun p : Row × Nat => Row.atCol p.1 a) xs.zipIdx
  let right := if a == b then left else index (fun p : Row × Nat => Row.atCol p.1 b) xs.zipIdx
  let hits := left.getD x [] ++ right.getD y []
  let unique := if a == b && x != y then hits else hits.eraseDups
  (unique.mergeSort (fun l r => l.2 ≤ r.2)).map Prod.fst

/-- A verified literal specialization. Single token column OR shares one index.
Multiple token slots may overlap, in which case the hit positions are coalesced. -/
def unionSeek (multi : Bool) : Expansion where
  apply g n := match n with
    | .filter (.or (.eq (.col a) (.lit x)) (.eq (.col b) (.lit y))) i =>
      match prior g i with
      | .values s xs =>
        if multi == (a != b) && a > 0 && b > 0 && x != .null && y != .null then
          let hits := mergePostings xs a b x y
          let p := Pred.or (.eq (.col a) (.lit x)) (.eq (.col b) (.lit y))
          if hits == xs.filter (test p) then .keep (.values s hits) else .keep n
        else .keep n
      | _ => .keep n
    | _ => .keep n
  sound := by
    intro db g n
    split
    · next a x b y i =>
      split
      · next s xs hi =>
        split
        · dsimp only
          split
          · next h =>
            simp only [Replacement.result, Replacement.keep, List.cons_append, List.nil_append,
              tables_cons, Node.exec, eq_of_beq h]
            rw [← prior_exec db g i, hi]
            rfl
          · rfl
        · rfl
      · rfl
    · rfl

private def histogram (col : Nat) (xs : Table) : Std.HashMap Cell Nat :=
  xs.foldr (fun r m => m.insert (Row.atCol r col) (m.getD (Row.atCol r col) 0 + 1)) ∅

private theorem histogram_eq (c : Nat) (xs : Table) (k : Cell) :
    (histogram c xs).getD k 0 = ((index (fun x => Row.atCol x c) xs).getD k []).length := by
  haveI : LawfulHashable Cell := ⟨fun _ _ h => by rw [eq_of_beq h]⟩
  rw [index_lookup]
  unfold histogram
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.foldr_cons, Std.HashMap.getD_insert, List.filter_cons]
    by_cases h : Row.atCol a c = k <;> simp [h, ih]

private theorem count_eq (c : Nat) (xs : Table) (v : Cell) (h : v ≠ .null) :
    (histogram c xs).getD v 0 =
      (xs.filter (test (.eq (.col c) (.lit v)))).length := by
  rw [histogram_eq, ← seek_eq]
  simp [seek, h]

def countStore : Expansion where
  apply g n := match n with
    | .aggregate agg i =>
      match prior g i with
      | .filter (.eq (.col c) (.lit v)) j =>
        match prior g j with
        | .values _ xs =>
          if isGlobalUnfilteredCount agg && c > 0 && v != .null then
            .keep (.values [.number] [[Cell.num ((histogram c xs).getD v 0)]])
          else .keep n
        | _ => .keep n
      | _ => .keep n
    | _ => .keep n
  sound := by
    intro db g n
    split
    · next agg i =>
      split
      · next c v j hi =>
        split
        · next s xs hj =>
          split
          · next h =>
            simp only [Bool.and_eq_true, bne_iff_ne] at h
            simp only [Replacement.result, Replacement.keep, List.cons_append, List.nil_append,
              tables_cons, Node.exec, isGlobalUnfilteredCount_run h.1.1, count_eq c xs v h.2]
            rw [← prior_exec db g i, hi, Node.exec, ← prior_exec db g j, hj]
            rfl
          · rfl
        · rfl
      · rfl
    · rfl


private def fromId : Pred := .eq (.col 0) (.col 1)

private theorem edgeTest (v : Cell) (b : Row) :
    test fromId (v :: b) = test (.eq (.col 0) (.lit v)) b := by
  change (v.sqlEq (Row.atCol b 0)).accept = ((Row.atCol b 0).sqlEq v).accept
  simp only [Cell.sqlEq, or_comm, eq_comm]

private def probe (xs edges : Table) : Table :=
  let idx := index (fun x => Row.atCol x 0) edges
  xs.flatMap fun a => (seek idx (Row.atCol a 0)).map (a ++ ·)

private theorem probe_eq (xs edges : Table) (hw : xs.all (fun x => x.length == 1) = true) :
    probe xs edges = joinRows .inner fromId xs edges := by
  simp only [probe, joinRows, List.filter_flatMap]
  apply List.flatMap_congr
  intro a ha
  have hl : a.length = 1 := eq_of_beq (List.all_eq_true.mp hw a ha)
  obtain ⟨v, rfl⟩ := List.length_eq_one_iff.mp hl
  rw [seek_eq, List.filter_map]
  congr 1
  apply List.filter_congr
  intro b _
  exact (edgeTest v b).symm

/-- Feed an ordered branch of bound IDs directly to a single outgoing-edge
index. Parallel edges and repeated IDs both retain their multiplicity. -/
def cartesianSeek : Expansion where
  apply g n := match n with
    | .filter p i =>
      match prior g i with
      | .join .inner (.const true) l r =>
        match prior g l, prior g r with
        | .values sl xs, .values sr edges =>
          if p == fromId && xs.all (fun x => x.length == 1) then
            .keep (.values (sl ++ sr) (probe xs edges))
          else .keep n
        | _, _ => .keep n
      | _ => .keep n
    | _ => .keep n
  sound := by
    intro db g n
    split
    · next p i =>
      split
      · next l r hi =>
        split
        · next sl xs sr edges hl hr =>
          split
          · next h =>
            simp only [Bool.and_eq_true, beq_iff_eq] at h
            simp only [Replacement.result, Replacement.keep, List.cons_append, List.nil_append,
              tables_cons, Node.exec, probe_eq xs edges h.2, h.1]
            rw [← prior_exec db g i, hi, Node.exec, ← prior_exec db g l, hl,
              ← prior_exec db g r, hr]
            simp [DAG.read, Node.exec, joinRows, List.filter_filter, test, Pred.eval, Truth.accept]
          · rfl
        · rfl
      · rfl
    · rfl

/-- A count of outgoing edges at a bound node needs only the degree histogram.
It counts parallel edges and self-loops, even when the target is NULL. -/
def degree : Expansion where
  apply g n := match n with
    | .aggregate agg i =>
      match prior g i with
      | .join .inner p l r =>
        match prior g l, prior g r with
        | .values _ [[v]], .values _ edges =>
          if isGlobalUnfilteredCount agg && p == fromId && v != .null then
            .keep (.values [.number] [[Cell.num ((histogram 0 edges).getD v 0)]])
          else .keep n
        | _, _ => .keep n
      | _ => .keep n
    | _ => .keep n
  sound := by
    intro db g n
    split
    · next agg i =>
      split
      · next p l r hi =>
        split
        · next sl v sr edges hl hr =>
          split
          · next h =>
            simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
            simp only [Replacement.result, Replacement.keep, List.cons_append, List.nil_append,
              tables_cons, Node.exec, isGlobalUnfilteredCount_run h.1.1, count_eq 0 edges v h.2]
            rw [← prior_exec db g i, hi, Node.exec, ← prior_exec db g l, hl,
              ← prior_exec db g r, hr, h.1.2]
            simp [DAG.read, Node.exec, joinRows, List.filter_map, Function.comp_def, edgeTest]
          · rfl
        · rfl
      · rfl
    · rfl

end SummonDB.Rules.Graph.Postings
