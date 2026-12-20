import SummonDB.IR.Expressions.Builtin
import SummonDB.Semantics.Nulls

namespace SummonDB

def DataType.checked (t : DataType) (x : Cell) := if t.accepts x then x else Cell.null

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
    let unit : ℚ := 10 ^ scale
    Cell.arith (fun x y => (x * unit + y * unit) / unit) a b
  | .isTrue => .scalar (.bool (a == .scalar (.bool true)))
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
