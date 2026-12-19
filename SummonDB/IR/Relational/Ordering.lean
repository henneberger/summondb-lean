namespace SummonDB

structure SortKey where
  col : Nat
  descending : Bool := false
  nullsFirst : Bool := false
  deriving Repr, DecidableEq, Hashable

end SummonDB
