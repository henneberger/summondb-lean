import SummonDB.IR.Windows.Core
import SummonDB.IR.Relational.Search

namespace SummonDB

inductive JoinKind where
  | inner | semi | anti
  | left (rightWidth : Nat)
  | right (leftWidth : Nat)
  | full (leftWidth rightWidth : Nat)
  deriving Repr, DecidableEq, Hashable

inductive Distribution where
  | single | broadcast | hash (keys : List Nat) | roundRobin
  deriving Repr, DecidableEq, Hashable

inductive Modification where
  | insert | delete
  | update (condition : Pred) (assignments : List Expr)
  deriving Repr, DecidableEq, Hashable

structure Iteration where
  condition : Pred
  project : List Expr
  all : Bool := false
  limit : Nat
  deriving Repr, DecidableEq, Hashable

structure AsOf where
  condition : Pred
  leftTime : Nat
  rightTime : Nat
  rightWidth : Option Nat := none
  deriving Repr, DecidableEq, Hashable

inductive TableFunction where
  | series (start stop step : Int)
  | search (query : SearchQuery) (snapshot : Table)
  deriving Repr, DecidableEq, Hashable

end SummonDB
