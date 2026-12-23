import SummonDB.IR.Types.Schema

namespace SummonDB

/-- Date/time components for `date_part`, `date_trunc`, `date_add`, and `date_diff`. -/
inductive DatePart where
  | year | quarter | month | day | dayOfWeek | dayOfYear | week | hour | minute | second
  deriving Repr, DecidableEq, Hashable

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
  -- Numeric & conditional builtins
  | modulo | negate | floor | ceil | round (places : Int)
  | least (t : DataType) | greatest (t : DataType) | nullif (t : DataType)
  -- String builtins
  | lower | upper | concat | contains | endsWith | trim | instr | replace (oldStr : String)
  -- Temporal builtins
  | datePart (part : DatePart)
  | dateTrunc (part : DatePart)
  | dateAdd (part : DatePart)
  | dateDiff (part : DatePart)
  -- Comparison builtins
  | lessThan | lessEq | greaterThan | greaterEq
  deriving Repr, DecidableEq, Hashable

def Builtin.result : Builtin → DataType
  | .coalesce t | .choose t _ | .lookup t _ | .cast t | .parameter t _
  | .least t | .greatest t | .nullif t => t
  | .mapChars _ | .slice .. | .lower | .upper | .concat | .trim | .replace _ => .scalar .text
  | .field _ k => .scalar k
  | .like | .equals | .boolOr | .boolAnd | .boolNot | .isTrue | .startsWith | .inArray
  | .contains | .endsWith | .lessThan | .lessEq | .greaterThan | .greaterEq => .scalar .boolean
  | .dateTrunc _ | .dateAdd _ => .scalar .date
  | .year | .divide | .subtract | .guardNum _ | .affine .. | .decimalAdd _ | .squaredDistance
  | .dateBucket _ | .charLength | .modulo | .negate | .floor | .ceil | .round _
  | .instr | .datePart _ | .dateDiff _ => .number

end SummonDB
