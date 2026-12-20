import SummonDB.Storage.RowIds
import SummonDB.Storage.Partition
import SummonDB.Storage.Connector

namespace SummonDB.Storage.AdvancedIndex
open Physical

private theorem deleteWhere (f : Row → Bool) (rows : Table) :
    matchBag false rows (rows.filter f) = rows.filter (fun r => !f r) := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    cases h : f r with
    | true => simp [matchBag, h, List.erase_cons_head, ih]
    | false =>
      have hn : r ∉ rs.filter f := by simp [h]
      have no : (rs.filter f).contains r = false := by simp [List.contains_iff_mem, h]
      simp [matchBag, h, no, List.erase_of_not_mem hn, ih]

private theorem updateWhere (f p : Row → Bool) (g : Row → Row) (rows : Table) :
    updateRows p g rows (rows.filter f) =
      rows.map (fun r => if f r && p r then g r else r) := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    cases h : f r with
    | true => simp [updateRows, h, List.erase_cons_head, ih]
    | false =>
      have no : (rs.filter f).contains r = false := by simp [List.contains_iff_mem, h]
      simp [updateRows, h, no, ih]

structure WriteSelection where
  target : String
  whereClause : Pred
  snapshot : Table
  input : Table
  valid : input = snapshot.filter (test whereClause)

def WriteSelection.prepare (table : String) (p : Pred) (rows : Table) : WriteSelection :=
  ⟨table, p, rows, rows.filter (test p), rfl⟩

def WriteSelection.apply (s : WriteSelection) (table : String) (old input : Table)
    (op : Modification) : Option {out : Table // out = op.run old input} := do
  guard (s.target == table)
  if h : old = s.snapshot ∧ input = s.input then
    match op with
    | .delete =>
      some ⟨old.filter (fun r => !test s.whereClause r), by
        rw [h.1, h.2, s.valid]
        exact (deleteWhere _ _).symm⟩
    | .update p es =>
      some ⟨old.map (fun r => if test s.whereClause r && test p r then project es r else r), by
        rw [h.1, h.2, s.valid]
        exact (updateWhere _ _ _ _).symm⟩
    | _ => none
  else none

structure Posting where
  source : Table
  pattern : Pred
  data : RowIndex source
  ids : List Nat
  valid : data.gather ids = source.filter (test pattern)

def rowIds (f : Row → Bool) (rows : Table) :=
  rows.zipIdx.filterMap fun (row, i) => if f row then some i else none

def Posting.check (rows : Table) (p : Pred) (ids : List Nat) : Option Posting :=
  let data : RowIndex rows := ⟨rows.toArray, by simp⟩
  if h : data.gather ids = rows.filter (test p) then some ⟨rows, p, data, ids, h⟩ else none

def Posting.register (rows : Table) (p : Pred) (candidate : Row → Bool) : Option Posting :=
  let data := rows.toArray
  let ids := (rowIds candidate rows).filter fun i => test p (data[i]?.getD [])
  Posting.check rows p ids

def Posting.scan (page : Posting) (p : Pred) (rows : Table) :
    Option {out : Table // out = rows.filter (test p)} :=
  if h : rows = page.source ∧ p = page.pattern then
    some ⟨page.data.gather page.ids, by rw [h.1, h.2]; exact page.valid⟩
  else none

def Posting.cover (page : Posting) (p : Pred) (es : List Expr) (rows : Table) :
    Option {out : Table // out = (rows.filter (test p)).map (project es)} :=
  if h : rows = page.source ∧ p = page.pattern then
    some ⟨page.ids.map (fun i => project es (page.data.data[i]?.getD [])), by
      rw [h.1, h.2, ← page.valid]
      simp [RowIndex.gather, Function.comp_def]⟩
  else none

def intersectIds : Nat → List Nat → List Nat → List Nat
  | 0, _, _ => []
  | _, [], _ | _, _, [] => []
  | fuel+1, x :: xs, y :: ys =>
    if x < y then intersectIds fuel (xs.dropWhile (· < y)) (y :: ys)
    else if y < x then intersectIds fuel (x :: xs) (ys.dropWhile (· < x))
    else x :: intersectIds fuel xs ys

def Posting.zigzag (a b : Posting) : Option Posting := do
  guard (a.source == b.source)
  let ids := intersectIds (a.ids.length + b.ids.length) a.ids b.ids
  Posting.check a.source (.and a.pattern b.pattern) ids

structure Directory where
  rows : Table
  col : Nat
  keys : Array Cell
  offsets : Std.HashMap Cell Nat
  hits : Std.HashMap Cell (List Nat)

def Directory.build (col : Nat) (rows : Table) : Directory :=
  let keys := (orderRows [{col := col}] rows).map (fun r => Row.atCol r col)
  let entries := keys.eraseDups
  let offsets := entries.zipIdx.foldl (fun (m : Std.HashMap Cell Nat) x => m.insert x.1 x.2) ∅
  let postings := rows.zipIdx.foldr (fun x (m : Std.HashMap Cell (List Nat)) =>
    let k := Row.atCol x.1 col
    m.insert k (x.2 :: m.getD k [])) ∅
  ⟨rows, col, entries.toArray, offsets, postings⟩

def Directory.adjacent (d : Directory) (start span : Nat) (key : Cell) : Option Nat :=
  ((List.range span).map (start + ·)).find? (fun j => d.keys[j]? == some key)

def Directory.seekScan (d : Directory) (span : Nat) (a b : Cell) : Option Posting := do
  let i ← d.offsets[a]?
  let j ← d.adjacent (i+1) span b <|> d.offsets[b]?
  let first ← d.keys[i]?
  let second ← d.keys[j]?
  let p := Pred.or (.eq (.col d.col) (.lit a)) (.eq (.col d.col) (.lit b))
  let hits := d.hits.getD first [] ++ d.hits.getD second []
  Posting.check d.rows p (hits.eraseDups.mergeSort (fun i j => decide (i ≤ j)))

def Directory.reverseLookup (d : Directory) (t : DataType) (pairs : List (Cell × Cell))
    (fallback wanted : Cell) : Option Posting :=
  let op := Builtin.lookup t pairs
  let p := Pred.eq (.call op (.col d.col) (.lit fallback)) (.lit wanted)
  let matching := d.keys.toList.filter fun k =>
    Truth.accept ((op.eval k fallback).sqlEq wanted)
  let ids := matching.flatMap (fun k => d.hits.getD k [])
  Posting.check d.rows p (ids.mergeSort (fun i j => decide (i ≤ j)))

structure Projection where
  source : Table
  columns : List Expr
  stored : Table
  valid : stored = source.map (project columns)

def Projection.build (rows : Table) (es : List Expr) : Projection :=
  ⟨rows, es, rows.map (project es), rfl⟩

def Projection.offer (s : Projection) (rows : Table) (es : List Expr) :
    Option {out : Table // out = rows.map (project es)} :=
  if h : s.columns = es ∧ s.source = rows then
    some ⟨s.stored, by rw [← h.1, ← h.2]; exact s.valid⟩
  else none

structure Extension where
  rows : Table
  indexed : EquiIndex
  valid : indexed.Matches rows

def Extension.build (rows : Table) (secondary primary : List Nat) : Extension :=
  let cols := (secondary ++ primary).eraseDups
  ⟨rows, .build cols rows, EquiIndex.build_matches cols rows⟩

def Extension.probe (x : Extension) (rows : Table) (p : Pred) :
    Option {out : Table // out = rows.filter (test p)} := do
  if h : x.rows = rows then
    let hit ← pointProbe x.indexed x.valid p
    return ⟨hit.val, by rw [← h]; exact hit.property⟩
  else none

def transient (p : Pred) (rows : Table) :
    Option {out : Table // out = rows.filter (test p)} :=
  match p with
  | .and cond key =>
    let cols := (extractPointLookup key).cols
    let idx : PartialIndex rows :=
      ⟨cond, .build cols (rows.filter (test cond)), EquiIndex.build_matches cols _⟩
    idx.probe (.and cond key)
  | _ => none



structure ArrayIndex where
  col : Nat
  rows : Table
  lists : Std.HashMap Atom (List Nat)

def ArrayIndex.build (col : Nat) (rows : Table) : ArrayIndex :=
  let postings := rows.zipIdx.foldr (fun x (m : Std.HashMap Atom (List Nat)) =>
    match Row.atCol x.1 col with
    | .array terms => terms.eraseDups.foldl
        (fun acc term => acc.insert term (x.2 :: acc.getD term [])) m
    | _ => m) ∅
  ⟨col, rows, postings⟩

def ArrayIndex.contains (d : ArrayIndex) (term : Atom) : Option Posting :=
  let cond := Expr.call .inArray (.lit (.scalar term)) (.col d.col)
  Posting.check d.rows (.eq cond (.lit (.scalar (.bool true)))) (d.lists.getD term [])

structure GroupOrder where
  source : Table
  keys : List SortKey
  ordered : Table
  valid : ordered = orderRows keys source

def GroupOrder.build (keys : List SortKey) (blocks : List Table) : Option GroupOrder :=
  let runs := (blocks.filter (fun b => !b.isEmpty)).map (orderRows keys)
  let sorted := runs.mergeSort (fun x y =>
    compareRows (x.headD []) (y.headD []) keys != .gt)
  let output := sorted.flatten
  if h : output = orderRows keys blocks.flatten then some ⟨blocks.flatten, keys, output, h⟩
  else none

def GroupOrder.slice (s : GroupOrder) (keys : List SortKey) (offset : Nat)
    (fetch : Option Nat) (rows : Table) :
    Option {out : Table // out = limitRows fetch ((orderRows keys rows).drop offset)} :=
  if h : keys = s.keys ∧ rows = s.source then
    some ⟨limitRows fetch (s.ordered.drop offset), by rw [h.1, h.2, s.valid]⟩
  else none

end SummonDB.Storage.AdvancedIndex
