import Std.Data.HashMap
import SummonDB.Semantics.Evaluation

namespace SummonDB.Storage

inductive PackedValue where
  | original (cell : Cell)
  | shortText (bits : UInt64)

namespace PackedValue

def decode : PackedValue → Cell
  | .original c => c
  | .shortText word =>
    let n := word.toNat
    let bytes := (List.range (n % 8)).map fun i =>
      UInt8.ofNat ((n / 8 / (256 ^ i)) % 256)
    ((String.fromUTF8? ⟨bytes.toArray⟩).map Cell.text).getD .null

def encode (cell : Cell) : {v : PackedValue // v.decode = cell} :=
  match cell with
  | .scalar (.text s) =>
    let bytes := s.toUTF8.data
    if bytes.size ≤ 7 then
      let data := bytes.toList.foldr (fun byte n => byte.toNat + 256 * n) 0
      let packed := shortText (UInt64.ofNat (8 * data + bytes.size))
      if h : packed.decode = .scalar (.text s) then ⟨packed, h⟩
      else ⟨.original (.scalar (.text s)), rfl⟩
    else ⟨.original (.scalar (.text s)), rfl⟩
  | c => ⟨.original c, rfl⟩

def writeRow (row : Row) : List PackedValue := row.map (fun c => (encode c).val)

def readRow (row : List PackedValue) : Row := row.map decode

theorem read_write (row : Row) : readRow (writeRow row) = row := by
  induction row with
  | nil => rfl
  | cons x xs ih =>
    change (encode x).val.decode :: readRow (writeRow xs) = x :: xs
    rw [(encode x).property, ih]

end PackedValue

structure CompactSpool where
  pages : Array (List PackedValue)

def CompactSpool.materialize (rows : Table) : CompactSpool :=
  ⟨(rows.map PackedValue.writeRow).toArray⟩

def CompactSpool.restore (s : CompactSpool) : Table :=
  s.pages.toList.map PackedValue.readRow

theorem CompactSpool.restore_materialize (rows : Table) :
    (materialize rows).restore = rows := by
  simp [restore, materialize, Function.comp_def, PackedValue.read_write]

def CompactSpool.gather (s : CompactSpool) (ids : List Nat) : Table :=
  ids.filterMap fun i => s.pages[i]?.map PackedValue.readRow

structure VersionHeader where
  key : Row
  version : ℚ
  slot : Nat

structure VersionPart where
  headers : List VersionHeader
  payload : CompactSpool

def VersionPart.write (keys : List Expr) (version : Expr) (rows : Table) : Option VersionPart := do
  let headers ← rows.zipIdx.mapM fun (row, i) => do
    let stamp ← (version.eval row).number?
    return VersionHeader.mk (project keys row) stamp i
  return ⟨headers, CompactSpool.materialize rows⟩

structure FinalSource where
  name : String
  parts : Array VersionPart

namespace FinalSource

structure Winner where
  version : ℚ
  part : Nat
  slot : Nat

def recordWinner (part : Nat) (index : Std.HashMap Row Winner) (h : VersionHeader) :
    Std.HashMap Row Winner :=
  if index[h.key]?.any (fun old => decide (h.version ≤ old.version)) then index
  else index.insert h.key ⟨h.version, part, h.slot⟩

theorem recordWinner_version (part : Nat) (index : Std.HashMap Row Winner) (h : VersionHeader) :
    ((recordWinner part index h)[h.key]?.map Winner.version) =
      some (max h.version ((index[h.key]?.map Winner.version).getD h.version)) := by
  haveI : LawfulHashable Row := ⟨fun _ _ he => by rw [eq_of_beq he]⟩
  unfold recordWinner
  cases he : index[h.key]? with
  | none =>
    simp only [he, Option.any_none, Bool.false_eq_true, ↓reduceIte, Std.HashMap.getElem?_insert_self]
    exact congrArg some (if_pos (RatCompat.le_refl h.version)).symm
  | some prev =>
    by_cases hv : h.version ≤ prev.version
    · simp only [he, Option.any_some, decide_eq_true hv, ↓reduceIte]
      exact congrArg some (if_pos hv).symm
    · simp only [he, Option.any_some, decide_eq_false hv, Bool.false_eq_true, ↓reduceIte,
        Std.HashMap.getElem?_insert_self]
      exact congrArg some (if_neg hv).symm

def winners (s : FinalSource) : List Winner :=
  let blocks := s.parts.toList.zipIdx
  let index := blocks.foldl (fun (m : Std.HashMap Row Winner) pair =>
    pair.1.headers.foldl (recordWinner pair.2) m) ∅
  let keys := blocks.flatMap (fun pair => pair.1.headers.map VersionHeader.key)
  keys.eraseDups.filterMap (fun k => index[k]?)

def scan (s : FinalSource) : Table :=
  s.winners.filterMap fun winner => do
    let part ← s.parts[winner.part]?
    let row ← part.payload.pages[winner.slot]?
    return PackedValue.readRow row

def offer (s : FinalSource) (name : String) (snapshot : Table) :
    Option {out : Table // out = snapshot} := do
  guard (name == s.name)
  let rows := s.scan
  if h : rows = snapshot then some ⟨rows, h⟩ else none

end FinalSource
end SummonDB.Storage
