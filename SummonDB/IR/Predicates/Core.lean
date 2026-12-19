import SummonDB.IR.Expressions.Core

namespace SummonDB

inductive Pred where
  | const (v : Bool)
  | unknown
  | isNull (a : Expr)
  | notDistinct (a b : Expr)
  | gt (a b : Expr)
  | eq (a b : Expr)
  | and (a b : Pred)
  | or (a b : Pred)
  | neg (p : Pred)
  deriving Repr, DecidableEq, Hashable

end SummonDB
