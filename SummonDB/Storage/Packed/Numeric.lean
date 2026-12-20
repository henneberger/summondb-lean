import Std.Data.HashMap
import SummonDB.Storage.RowIds

namespace SummonDB.Storage.PackedIndex

/-- Columns are processed in bounded groups. Positions remain local to one
group until selection, so the bitmap never needs to span the table. -/
def groups {α : Type} (size : Nat) (xs : List α) : List (List α) :=
  let rec loop (rest : List α) : Nat → List (List α)
    | 0 => []
    | fuel+1 =>
      if rest.isEmpty then [] else
        rest.take (size+1) :: loop (rest.drop (size+1)) fuel
  loop xs (xs.length / (size+1) + 1)

def integer : Cell → Option Int
  | .scalar (.num q) => if q.den == 1 then some q.num else none
  | _ => none

def instant : Cell → Option Int
  | .scalar (.date d) | .scalar (.timestamp d) => some d
  | _ => none

def setBit (word pos : Nat) := word ||| (1 <<< pos)

def pack (bits : Nat) (digits : List Nat) : Nat :=
  digits.foldr (fun x word => x ||| (word <<< bits)) 0

def unpack (bits word pos : Nat) : Nat :=
  (word >>> (pos * bits)) &&& ((1 <<< bits) - 1)

structure Frame where
  base : Int
  offsets : List Nat
  valid : Nat

/-- Put NULLs in the zero lane and remember their validity separately. -/
def Frame.encode (col : Nat) (rows : Table) : Option Frame := do
  let cells := rows.map fun r => r.atCol col
  guard (cells.all fun x => x == .null || (integer x).isSome)
  let low := (cells.filterMap integer).min?.getD 0
  let valid := cells.zipIdx.foldl (fun m e => if e.1 == .null then m else setBit m e.2) 0
  return ⟨low, cells.map (fun x => ((integer x).getD low - low).toNat), valid⟩

/-- Fold the query literal into the frame once, retaining the strict
inequality for negative base values and thresholds below the base. -/
def Frame.folded (f : Frame) (threshold : Int) : Nat :=
  let bound := threshold - f.base
  if bound < 0 then f.valid else
    f.offsets.zipIdx.foldl (fun m e =>
      if bound.toNat < e.1 && f.valid.testBit e.2 then setBit m e.2 else m) 0

/-- Parallel comparison of four 15-bit offsets in a 64-bit word. Each lane
has a guard bit that absorbs the borrow from the lower fifteen bits. -/
private def laneMask (bound : Nat) (values : List Nat) : Nat :=
  let guards : UInt64 := 0x8000800080008000
  let rep : UInt64 := 0x0001000100010001
  let packed := (pack 16 values).toUInt64
  let comparison := ((packed ||| guards) - rep * bound.toUInt64) &&& guards
  (List.range values.length).foldl (fun mask i =>
    if comparison.toNat.testBit (16*i+15) then setBit mask i else mask) 0

def Frame.parallel (f : Frame) (threshold : Int) : Option Nat := do
  guard (f.offsets.all fun x => x < 32768)
  let bound := threshold - f.base + 1
  if bound ≤ 0 then return f.valid
  if bound ≥ 32768 then return 0
  let masks := (groups 3 f.offsets).map (laneMask bound.toNat)
  return (pack 4 masks) &&& f.valid

/-- Bit-sliced comparison, from the highest slice down. Once a lane is
strictly greater than the bound its lower slices are irrelevant. -/
def Frame.sliced (f : Frame) (threshold : Int) : Nat :=
  let bound := threshold - f.base
  if bound < 0 then f.valid else
    let high := f.offsets.foldl max 0
    if high ≤ bound.toNat then 0 else
      let bits := (List.range (Nat.log2 high + 1)).reverse
      let slices := bits.map fun b =>
        (b, f.offsets.zipIdx.foldl (fun m e => if e.1.testBit b then setBit m e.2 else m) 0)
      let state := slices.foldl (fun (pair : Nat × Nat) e =>
        let ones := pair.1 &&& e.2
        if bound.toNat.testBit e.1 then (ones, pair.2)
        else (pair.1 ^^^ ones, pair.2 ||| ones)) (f.valid, 0)
      state.2

inductive RangeMode where
  | auto | lanes | sliced | folded | blocks | cracking
  deriving Repr, DecidableEq

private def bitmap (mode : RangeMode) (c : Nat) (threshold : Int) (block : Table) :
    Option Table := do
  let f ← Frame.encode c block
  let mask ← match mode with
    | .folded => some (f.folded threshold)
    | .sliced => some (f.sliced threshold)
    | .lanes => f.parallel threshold
    | _ => f.parallel threshold <|> some (f.sliced threshold)
  return block.zipIdx.filterMap fun x => if mask.testBit x.2 then some x.1 else none

/-- One-dimensional block tree with sorted leaves. Restore row-ID order
after range pruning, so the choice of partition is unobservable. -/
private inductive BlockTree where
  | leaf (points : List (Int × Nat))
  | branch (lo hi : Int) (l r : BlockTree)

private def splitBlocks (points : List (Int × Nat)) : Nat → BlockTree
  | 0 => .leaf points
  | fuel+1 =>
    if points.length ≤ 16 then .leaf points else
      let split := points.length / 2
      let lo := (points.head?.getD (0,0)).1
      let hi := (points.getLast?.getD (0,0)).1
      .branch lo hi (splitBlocks (points.take split) fuel) (splitBlocks (points.drop split) fuel)

private def rangeIds (lo : Int) (upper : Option Int) : BlockTree → List Nat
  | .leaf points =>
    points.filterMap fun (v,i) =>
      if lo ≤ v && upper.all (fun hi => v < hi) then some i else none
  | .branch low high l r =>
    if high < lo || upper.any (fun hi => hi ≤ low) then []
    else rangeIds lo upper l ++ rangeIds lo upper r

def blockIds (values : List (Int × Nat)) (lo : Int) (upper : Option Int) : List Nat :=
  let sorted := values.mergeSort fun a b => a.1 ≤ b.1
  let tree := splitBlocks sorted (Nat.log2 sorted.length + 1)
  (rangeIds lo upper tree).mergeSort (fun x y => x ≤ y)

def byId (rows : Table) (ids : List Nat) : Table :=
  let data := rows.toArray
  ids.filterMap fun i => data[i]?

def numeric (mode : RangeMode) (c : Nat) (v : Cell) (rows : Table) : Option Table := do
  let threshold ← integer v
  if mode == .blocks then
    let values := rows.zipIdx.filterMap fun e =>
      (integer (e.1.atCol c)).map fun x => (x,e.2)
    return byId rows (blockIds values (threshold+1) none)
  else
    let blocks ← (groups 63 rows).mapM (bitmap mode c threshold)
    return blocks.flatten

/-- DATE_BUCKET(t,span) = k becomes the half-open instant interval
[k*span,(k+1)*span), even for instants preceding the epoch. -/
def bucketTags (c span : Nat) (v : Cell) (rows : Table) : Option Table := do
  guard (span != 0)
  let tag ← integer v
  let lo := tag * (span : Int)
  let hi := lo + (span : Int)
  let points := rows.zipIdx.filterMap fun e =>
    (instant (e.1.atCol c)).map fun x => (x,e.2)
  let tagged := (blockIds points lo (some hi)).map fun i => (tag,i)
  return byId rows (tagged.map Prod.snd)

end SummonDB.Storage.PackedIndex
