import SummonDB.Storage.Packed.Numeric
import SummonDB.Storage.Connector

namespace SummonDB.Storage.PackedIndex

/-- Reverse a lookup comparison into membership in source keys. Only the
first occurrence of a key determines the output. NULL takes the fallback. -/
private def reverseLookup (t : DataType) (branches : List (Cell × Cell))
    (defaultValue wanted : Cell) (col : Nat) (rows : Table) : Table :=
  let accept := fun v => ((t.checked v).sqlEq wanted).accept
  let misses := accept defaultValue
  let keys : Std.HashMap Cell Bool := branches.foldr (fun b m =>
    if b.1 == .null then m else m.insert b.1 (accept b.2)) ∅
  rows.filter fun r => keys.getD (r.atCol col) misses

/-- Bucket a supplied set of integral H3 cell IDs by the common high-order
region bits. This path expects an existing cell cover, supplied as an array.
It preserves full ID equality after the coarse region test. -/
private def cellCover (col : Nat) (values : List Atom) (rows : Table) : Option Table := do
  let ids ← values.mapM (fun atom => integer (.scalar atom))
  guard (ids.all fun x => 0 ≤ x)
  let regions : Std.HashMap Nat (List Nat) := ids.foldl (fun m x =>
    let key := x.toNat >>> 45
    m.insert key (x.toNat :: m.getD key [])) ∅
  return rows.filter fun r =>
    match integer (r.atCol col) with
    | none => false
    | some x => 0 ≤ x && (regions.getD (x.toNat >>> 45) []).contains x.toNat

/-- An append-only part has a small hot suffix and a directory for older
keys. A validated unique key serves one row directly. Non-unique keys
restore all matches, cold occurrences first. -/
structure KeyBlock where
  col : Nat
  rows : Table
  hot : Std.HashMap Cell Table
  cold : Std.HashMap Cell Table
  disjoint : Bool
  complete : ∀ x, cold.getD x [] ++ hot.getD x [] = rows.filter (fun r => r.atCol col == x)
  skipCold : disjoint → ∀ x, (hot.getD x []).isEmpty = false → cold.getD x [] = []

private def groupKeys (col : Nat) (rows : Table) : Std.HashMap Cell Table :=
  rows.foldr (fun r m => m.insert (r.atCol col) (r :: m.getD (r.atCol col) [])) ∅

private theorem groupKeys_eq (col : Nat) (rows : Table) (x : Cell) :
    (groupKeys col rows).getD x [] = rows.filter (fun r => r.atCol col == x) := by
  haveI : LawfulHashable Cell := ⟨fun _ _ h => by rw [eq_of_beq h]⟩
  unfold groupKeys
  induction rows with
  | nil => simp
  | cons r rows ih =>
    rw [List.foldr_cons, Std.HashMap.getD_insert, List.filter_cons]
    by_cases h : r.atCol col = x <;> simp [h, ih]

def KeyBlock.build (col recent : Nat) (rows : Table) : KeyBlock :=
  let split := rows.length - recent
  let hot := groupKeys col (rows.drop split)
  let cold := groupKeys col (rows.take split)
  let disjoint := (rows.take split).all (fun r => (hot.getD (r.atCol col) []).isEmpty)
  ⟨col, rows, hot, cold, disjoint, by
    intro x
    simp only [cold, hot, groupKeys_eq, ← List.filter_append, List.take_append_drop], by
    intro hd x hit
    change (groupKeys col (rows.take split)).getD x [] = []
    rw [groupKeys_eq]
    apply List.filter_eq_nil_iff.mpr
    intro r hr he
    unfold disjoint at hd
    have hempty := List.all_eq_true.mp hd r hr
    rw [eq_of_beq he, hit] at hempty
    cases hempty⟩

def KeyBlock.point (b : KeyBlock) (x : Cell) : Table :=
  if x == .null then [] else
    let recent := b.hot.getD x []
    if b.disjoint && !recent.isEmpty then recent else b.cold.getD x [] ++ recent

theorem KeyBlock.point_eq (b : KeyBlock) (v : Cell) :
    b.point v = b.rows.filter (test (.eq (.col b.col) (.lit v))) := by
  simp only [point]
  split
  · next h =>
    simp [eq_of_beq h, test, Pred.eval, Expr.eval, Cell.sqlEq, Truth.accept]
  · next h =>
    have hv : v ≠ .null := by simpa using h
    have same : b.rows.filter (fun r => r.atCol b.col == v) =
        b.rows.filter (test (.eq (.col b.col) (.lit v))) := by
      apply List.filter_congr
      intro r _
      by_cases hnull : Row.atCol r b.col = .null
      · simp [hnull, test, Pred.eval, Expr.eval, Cell.sqlEq, Truth.accept, Ne.symm hv]
      · apply Bool.eq_iff_iff.mpr
        simp [hnull, test, Pred.eval, Expr.eval, Cell.sqlEq, Truth.accept, hv]
    rw [← same, ← b.complete v]
    split
    · next hm =>
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hm
      rw [b.skipCold hm.1 v hm.2, List.nil_append]
    · rfl

def KeyBlock.read (b : KeyBlock) (p : Pred) (rows : Table) :
    Option {out : Table // out = rows.filter (test p)} :=
  match p with
  | .eq (.col c) (.lit v) =>
    if h : rows = b.rows ∧ c = b.col then
      some ⟨b.point v, by rw [h.1, h.2]; exact b.point_eq v⟩
    else none
  | _ => none

def selectRows (mode : RangeMode) (keys : List KeyBlock) (p : Pred) (rows : Table) :
    Option Table :=
  match p with
  | .gt (.col c) (.lit v) => numeric mode c v rows
  | .eq (.call (.dateBucket span) (.col c) _) (.lit tag) => bucketTags c span tag rows
  | .eq (.call (.lookup t pairs) (.col c) (.lit fallback)) (.lit value) =>
    some (reverseLookup t pairs fallback value c rows)
  | .eq (.call .inArray (.col c) (.lit (.array cells))) (.lit (.scalar (.bool true))) =>
    cellCover c cells rows
  | .eq (.col c) (.lit v) =>
    (keys.find? fun b => b.col == c && b.rows == rows).map (fun b => b.point v)
  | _ => none

/-- A reusable selection is admitted once against its immutable input. A
different input or predicate cannot reuse its proof. -/
structure Selection where
  source : Table
  predicate : Pred
  output : Table
  valid : output = source.filter (test predicate)

def Selection.prepare (mode : RangeMode) (keys : List KeyBlock) (p : Pred) (rows : Table) :
    Option Selection := do
  let out ← selectRows mode keys p rows
  if he : out = rows.filter (test p) then return ⟨rows,p,out,he⟩ else none

def Selection.read (s : Selection) (p : Pred) (rows : Table) :
    Option {out : Table // out = rows.filter (test p)} :=
  if h : p = s.predicate ∧ rows = s.source then
    some ⟨s.output, by rw [h.1, h.2]; exact s.valid⟩
  else none

/-- Compile repeated field extraction into one pass per record. Ignore
unreferenced fields and preserve the first occurrence of repeated names. -/
private def extract (es : List Expr) (rows : Table) : Option Table := do
  let (.call (.field _ _) (.col c) _) :: _ := es | none
  let fields ← es.mapM fun e => do
    let .call (.field name kind) (.col col) _ := e | none
    guard (col == c)
    return (name, kind)
  let needed := fields.map Prod.fst
  return rows.map fun r =>
    let pairs := match r.atCol c with
      | .record xs => xs
      | _ => []
    let values : Std.HashMap String Cell := pairs.foldr (fun kv m =>
      if needed.contains kv.1 then m.insert kv.1 (.scalar kv.2) else m) ∅
    fields.map fun f => (DataType.scalar f.2).checked (values.getD f.1 .null)

/-- The scalar program is selected once per batch. A type mismatch declines
the specialized loop before any result is offered. -/
private def mono (es : List Expr) (rows : Table) : Option Table := do
  let (col, op) ← match es with
    | [.add (.col c) (.lit (.scalar (.num x)))] => some (c, fun y : ℚ => y+x)
    | [.mul (.col c) (.lit (.scalar (.num x)))] => some (c, fun y : ℚ => y*x)
    | _ => none
  let numbers ← rows.mapM (fun r => (r.atCol col).number?)
  return numbers.map fun x => [Cell.num (op x)]

/-- Global OID chains are resolved before touching the wide payload.
Each array maps positions to the next array, ending in a local row ID. -/
structure Chain where
  values : Array Row
  maps : List (Array Nat)
  count : Nat

def Chain.resolve (a : Chain) (i : Nat) : Option Nat :=
  a.maps.foldlM (fun current m => m[current]?) i

def Chain.gather (a : Chain) (es : List Expr) : Option Table :=
  (List.range a.count).mapM fun i => do
    let pos ← a.resolve i
    let row ← a.values[pos]?
    return SummonDB.project es row

def projection (chains : List Chain) (es : List Expr) (rows : Table) :
    Option {out : Table // out = rows.map (SummonDB.project es)} := do
  let out ← extract es rows <|> mono es rows <|> (do
    let chain ← chains.find? (fun a => a.count == rows.length)
    chain.gather es)
  if he : out = rows.map (SummonDB.project es) then return ⟨out,he⟩ else none

/-- Read nearby selected positions in a single range. Extra rows in the
range are never exposed by the final gather. -/
structure Span where
  first : Nat
  last : Nat
  idsRev : List Nat

def ranges (gap : Nat) (ids : List Nat) : List Span :=
  let add : List Span → Nat → List Span := fun (acc : List Span) (i : Nat) =>
    match acc with
    | [] => [⟨i,i,[i]⟩]
    | s :: rest =>
      if i ≤ s.last + gap + 1 then {s with last := i, idsRev := i :: s.idsRev} :: rest
      else ⟨i,i,[i]⟩ :: acc
  (ids.foldl add []).reverse

private def readSpan (payload : Array Row) (es : List Expr) (s : Span) : Table :=
  let block := payload.extract s.first (s.last+1)
  s.idsRev.reverse.map fun i => SummonDB.project es (block[i-s.first]?.getD [])

/-- Each remote part first returns an ID vector. Only after combining those
vectors do we request coalesced payload ranges. Tasks are joined in source
order, including repeated rows and independently empty parts. -/
def gatherParts (parallel : Bool) (gap : Nat) (parts : List Table)
    (p : Pred) (es : List Expr) : Table :=
  let select := fun t : Table => t.zipIdx.filterMap fun e =>
    if test p e.1 then some e.2 else none
  let selected := if parallel then
      (parts.map fun t => Task.spawn fun _ => select t).map Task.get
    else parts.map select
  let requests := (parts.zip selected).flatMap fun e =>
    let payload := e.1.toArray
    (ranges gap e.2).map fun span => (payload,span)
  if parallel then
    (requests.map fun req => Task.spawn fun _ => readSpan req.1 es req.2).flatMap Task.get
  else requests.flatMap fun req => readSpan req.1 es req.2

def partitioned (parts : SourceBlocks rows) (p : Pred) :
    {out : Table // out = rows.filter (test p)} :=
  parts.run (·.filter (test p)) rfl (by intros; simp)

end SummonDB.Storage.PackedIndex
