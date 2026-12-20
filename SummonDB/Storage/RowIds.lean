import SummonDB.Metadata.Ordering.TopK
import SummonDB.Storage.Pruning.Ordering
import SummonDB.Storage.Columnar.Capability

namespace SummonDB.Storage

structure RowIndex (rows : Table) where
  data : Array Row
  represents : data.toList = rows

def RowIndex.gather {rows : Table} (index : RowIndex rows) (ids : List Nat) : Table :=
  ids.map fun i => index.data[i]?.getD []

inductive OrderedAccess (rows : Table) (keys : List SortKey) where
  | clustered (ordered : orderRows keys rows = rows)
  | secondary (index : RowIndex rows) (ids : List Nat)
      (sorted : index.gather ids = orderRows keys rows)

abbrev OrderProvider := (rows : Table) → (keys : List SortKey) → Option (OrderedAccess rows keys)

private def comparableKeys (rows : Table) (keys : List SortKey) : Bool :=
  keys.all fun k =>
    let pivot := (rows.find? fun r => Row.atCol r k.col != .null).getD []
    rows.all fun r => Row.atCol r k.col == .null || cellComparable (Row.atCol r k.col) (Row.atCol pivot k.col)

private theorem comparableKeys_sound (rows : Table) (keys : List SortKey)
    (h : comparableKeys rows keys) : KeysComparable (· ∈ rows) keys := by
  intro k hk a b ha hb na nb
  have col := List.all_eq_true.mp h k hk
  have left := List.all_eq_true.mp col a ha
  have right := List.all_eq_true.mp col b hb
  simp only [Bool.or_eq_true, beq_iff_eq, na, nb, false_or] at left right
  exact cellComparable_trans left (cellComparable_symm right)

private def scanSlice (rows : Table) (keys : List SortKey) (offset : Nat) (fetch : Option Nat) :
    {out : Table // out = limitRows fetch ((orderRows keys rows).drop offset)} :=
  match keys, fetch with
  | k :: ks, some n =>
    if hn : n = 0 then ⟨[], by simp [limitRows, hn]⟩
    else if offset + n ≤ 32 then
      if hc : comparableKeys rows (k :: ks) then
        ⟨topKSlice (k :: ks) offset n rows, topKSlice_eq_sort_slice (List.cons_ne_nil k ks)
          offset n rows (comparableKeys_sound _ _ hc)⟩
      else ⟨_, rfl⟩
    else ⟨_, rfl⟩
  | _, _ => ⟨_, rfl⟩

def orderedSlice (provider : OrderProvider) (keys : List SortKey) (offset : Nat)
    (fetch : Option Nat) (rows : Table) : Table :=
  match provider rows keys with
  | some (.clustered _) => limitRows fetch (rows.drop offset)
  | some (.secondary index ids _) =>
    index.gather (match fetch with
      | none => ids.drop offset
      | some n => (ids.drop offset).take n)
  | none => (scanSlice rows keys offset fetch).val

theorem orderedSlice_correct (provider : OrderProvider) (keys : List SortKey) (offset : Nat)
    (fetch : Option Nat) (rows : Table) :
    orderedSlice provider keys offset fetch rows = limitRows fetch ((orderRows keys rows).drop offset) := by
  unfold orderedSlice
  split
  · next h _ => rw [h]
  · next index ids h _ =>
    rw [← h]
    cases fetch <;> simp [RowIndex.gather, limitRows]
  · exact (scanSlice rows keys offset fetch).property

structure PostingPage where
  rows : Table
  index : RowIndex rows
  columnar : ColumnarProvider := fun _ => none
  hits : (p : Pred) → Option {ids : List Nat // index.gather ids = rows.filter (test p)}

def PostingPage.scan (page : PostingPage) (pred : Pred) : Table :=
  match page.hits pred with
  | some found => page.index.gather found.val
  | none => match pred with
    | .and a b =>
      match page.hits a with
      | some found => (page.index.gather found.val).filter (test b)
      | none => match page.hits b with
        | some found => (page.index.gather found.val).filter (test a)
        | none => execFilterWithColumnar page.columnar pred page.rows
    | _ => execFilterWithColumnar page.columnar pred page.rows

theorem PostingPage.scan_correct (page : PostingPage) (pred : Pred) :
    page.scan pred = page.rows.filter (test pred) := by
  unfold scan
  split
  · next found _ => exact found.property
  · split
    · split
      · next found _ =>
        rw [found.property, List.filter_filter]
        apply List.filter_congr
        intro a _
        simp [test_and, Bool.and_comm]
      · split
        · next found _ =>
          rw [found.property, List.filter_filter]
          apply List.filter_congr
          intro a _
          simp [test_and, Bool.and_comm]
        · exact execFilterWithColumnar_correct _ _ _
    · exact execFilterWithColumnar_correct _ _ _

def PostingPage.count (page : PostingPage) (pred : Pred) : Nat :=
  match page.hits pred with
  | some found => found.val.length
  | none => (page.scan pred).length

theorem PostingPage.count_correct (page : PostingPage) (pred : Pred) :
    page.count pred = (page.rows.filter (test pred)).length := by
  unfold count
  split
  · next found _ => simpa [RowIndex.gather] using congrArg List.length found.property
  · rw [scan_correct]

theorem countPages (pages : List PostingPage) (pred : Pred) :
    (pages.map (·.count pred)).sum =
      ((pages.flatMap PostingPage.rows).filter (test pred)).length := by
  induction pages with
  | nil => rfl
  | cons page pages ih => rw [List.map_cons, List.sum_cons, ih, List.flatMap_cons, List.filter_append, List.length_append, PostingPage.count_correct]

end SummonDB.Storage
