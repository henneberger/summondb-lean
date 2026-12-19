import SummonDB.IR.Types.Row

namespace SummonDB

inductive ScalarType where
  | null | number | boolean | text | binary | date | timestamp | interval
  deriving Repr, DecidableEq, Hashable

inductive DataType where
  | scalar (kind : ScalarType)
  | array (element : ScalarType)
  | map (key value : ScalarType)
  | record (fields : List (String × ScalarType))
  deriving Repr, DecidableEq, Hashable

def DataType.number := scalar .number
def DataType.null := scalar .null
abbrev Schema := List DataType
abbrev Schemas := String → Option Schema

def Atom.kind : Atom → ScalarType
  | .null => .null
  | .num _ => .number
  | .bool _ => .boolean
  | .text _ => .text
  | .binary _ => .binary
  | .date _ => .date
  | .timestamp _ => .timestamp
  | .interval _ => .interval

def ScalarType.accepts (t : ScalarType) (x : Atom) := x == .null || x.kind == t

def DataType.accepts (t : DataType) (x : Cell) : Bool :=
  x == .null || match t, x with
  | .scalar k, .scalar a => k.accepts a
  | .array k, .array xs => xs.all k.accepts
  | .map k v, .map es => es.all fun (a,b) => k.accepts a && v.accepts b
  | .record fs, .record es => fs.length == es.length &&
    (fs.zip es).all fun ((n,k),(m,a)) => n == m && k.accepts a
  | _, _ => false

def DataType.compatible (t u : DataType) := t == .null || u == .null || t == u

def DataType.ordered : DataType → Bool
  | .scalar _ => true
  | _ => false

def Schema.accepts (s : Schema) (r : Row) :=
  s.length == r.length && (s.zip r).all (fun (t,x) => t.accepts x)

def Schema.inBounds (s : Schema) (cols : List Nat) := cols.all (· < s.length)

end SummonDB
