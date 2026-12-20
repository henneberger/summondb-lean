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
  deriving Repr, DecidableEq, Hashable

def Builtin.result : Builtin → DataType
  | .coalesce t | .choose t _ | .lookup t _ | .cast t | .parameter t _ => t
  | .field _ k => .scalar k
  | .isTrue | .startsWith | .inArray => .scalar .boolean
  | .affine .. | .decimalAdd _ | .squaredDistance | .dateBucket _ => .number

end SummonDB
