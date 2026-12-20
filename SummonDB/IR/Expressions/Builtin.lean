import SummonDB.IR.Types.Schema

namespace SummonDB

inductive Builtin where
  | coalesce (t : DataType)
  | choose (t : DataType) (yes : Cell)
  | lookup (t : DataType) (branches : List (Cell × Cell))
  | cast (t : DataType)
  | field (name : String) (kind : ScalarType)
  | parameter (t : DataType) (value : Cell)
  | affine (slope intercept : ℚ)
  | decimalAdd (scale : Nat)
  | isTrue
  | startsWith
  | inArray
  | dateBucket (span : Nat)
  | squaredDistance
  | charLength
  | mapChars (mapping : Array (Char × Char))
  | like | year | divide | subtract
  | equals | boolOr | boolAnd | boolNot
  | guardNum (onTrue : Bool)
  | slice (start length : Nat)
  deriving Repr, DecidableEq, Hashable

def Builtin.result : Builtin → DataType
  | .coalesce t | .choose t _ | .lookup t _ | .cast t | .parameter t _ => t
  | .mapChars _ | .slice .. => .scalar .text
  | .field _ k => .scalar k
  | .like | .equals | .boolOr | .boolAnd | .boolNot | .isTrue | .startsWith | .inArray => .scalar .boolean
  | .year | .divide | .subtract | .guardNum _ | .affine .. | .decimalAdd _ | .squaredDistance | .dateBucket _ | .charLength => .number

end SummonDB
