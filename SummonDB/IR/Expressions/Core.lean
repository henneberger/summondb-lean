import SummonDB.IR.Expressions.Builtin

namespace SummonDB

inductive Expr where
  | abs (x : Expr)
  | lit (v : Cell)
  | col (i : Nat)
  | add (a b : Expr)
  | mul (a b : Expr)
  | call (op : Builtin) (a b : Expr)
  deriving Repr, DecidableEq, Hashable

end SummonDB
