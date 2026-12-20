import SummonDB.IR.Expressions.Builtin
import SummonDB.Semantics.Nulls

namespace SummonDB

def DataType.checked (t : DataType) (x : Cell) := if t.accepts x then x else Cell.null

private def truthCell : Truth → Cell
  | none => .null
  | some b => .scalar (.bool b)

private def cellTruth : Cell → Truth
  | .scalar (.bool b) => some b
  | _ => none

-- LIKE without ESCAPE. Track the matching prefixes after each pattern character.
private def likePattern (s pat : String) : Bool := Id.run do
  let mut state := #[true] ++ Array.replicate s.length false
  for p in pat.toList do
    let mut next := #[p == '%' && state[0]!]
    for (c,i) in s.toList.zipIdx do
      next := next.push (if p == '%' then next[i]! || state[i+1]!
        else (p == '_' || p == c) && state[i]!)
    state := next
  return state[s.length]!

-- March-based Gregorian cycles, relative to 1970-01-01.
private def yearOfDay (days : Int) : Int :=
  let z := days + 719468
  let d := z % 146097
  let y := (d - d / 1460 + d / 36524 - d / 146096) / 365
  let doy := d - (365 * y + y / 4 - y / 100)
  z / 146097 * 400 + y + if doy ≥ 306 then 1 else 0

def Builtin.raw (op : Builtin) (a b : Cell) : Cell :=
  match op with
  | .coalesce _ => if a = .null then b else a
  | .choose _ yes => if a = .scalar (.bool true) then yes else b
  | .lookup _ cases =>
    if a = .null then b else
      ((cases.find? fun kv => kv.1 == a).map Prod.snd).getD b
  | .cast _ => a
  | .field name _ =>
    match a with
    | .record fields => ((fields.find? fun kv => kv.1 == name).map (Cell.scalar ∘ Prod.snd)).getD .null
    | _ => .null
  | .parameter _ value => value
  | .affine m c => Cell.arith (· + ·) (Cell.arith (· * ·) a (.num m)) (.num c)
  | .decimalAdd scale =>
    let unit : ℚ := ((10 ^ scale : Nat) : ℚ)
    Cell.arith (fun x y => (x * unit + y * unit) / unit) a b
  | .isTrue => .scalar (.bool (a == .scalar (.bool true)))
  | .like =>
    match a,b with
    | .scalar (.text s), .scalar (.text pat) => truthCell (some (likePattern s pat))
    | _,_ => .null
  | .year =>
    match a with
    | .scalar (.date d) => .num (yearOfDay d)
    | _ => .null
  | .slice start len =>
    match a with
    | .scalar (.text s) => .text (String.mk ((s.toList.drop (start-1)).take len))
    | _ => .null
  | .equals => truthCell (a.sqlEq b)
  | .boolOr => truthCell (Truth.or (cellTruth a) (cellTruth b))
  | .boolAnd => truthCell (Truth.and (cellTruth a) (cellTruth b))
  | .boolNot => truthCell (Truth.neg (cellTruth a))
  | .guardNum onTrue => if (cellTruth a).accept == onTrue then b else .null
  | .divide => if b.number? == some 0 then .null else Cell.arith (· / ·) a b
  | .subtract => Cell.arith (· - ·) a b
  | .mapChars pairs =>
    match a with
    | .scalar (.text s) => .text (s.map fun c => ((pairs.find? (·.1 == c)).map Prod.snd).getD c)
    | _ => .null
  | .charLength =>
    match a with
    | .scalar (.text s) => .num s.length
    | _ => .null
  | .startsWith =>
    match a, b with
    | .scalar (.text s), .scalar (.text pat) => .scalar (.bool (s.startsWith pat))
    | _, _ => .null
  | .inArray =>
    match a, b with
    | .scalar v, .array vs =>
      if vs.isEmpty then .scalar (.bool false)
      else if v = .null then .null
      else if vs.contains v then .scalar (.bool true)
      else if vs.contains .null then .null else .scalar (.bool false)
    | _, _ => .null
  | .dateBucket span =>
    match a with
    | .scalar (.date d) | .scalar (.timestamp d) =>
      if span = 0 then .null else .num ((d / (span : Int) : Int) : ℚ)
    | _ => .null
  | .squaredDistance =>
    match a, b with
    | .array xs, .array ys =>
      if xs.length = ys.length then
        (xs.zip ys).foldl (fun total pair =>
          Cell.arith (· + ·) total (Cell.arith (fun x y => (x-y)*(x-y))
            (.scalar pair.1) (.scalar pair.2))) (Cell.num 0)
      else .null
    | _, _ => .null

def Builtin.eval (op : Builtin) (a b : Cell) := op.result.checked (op.raw a b)

end SummonDB
