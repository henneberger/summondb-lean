import SummonDB.IR.Relational.Ordering
import SummonDB.IR.Predicates.Core

namespace SummonDB

inductive Aggregate where
  | count
  | countExpr (e : Expr)
  | sum (e : Expr)
  | avg (e : Expr)
  | min (e : Expr)
  | max (e : Expr)
  deriving Repr, DecidableEq, Hashable

structure AggCall where
  fn : Aggregate
  distinct : Bool := false
  filter : Pred := .const true
  order : List SortKey := []
  deriving Repr, DecidableEq, Hashable

structure Grouping where
  keys : List Expr := []
  sets : Option (List (List Nat)) := none
  calls : List AggCall
  deriving Repr, DecidableEq, Hashable

end SummonDB
