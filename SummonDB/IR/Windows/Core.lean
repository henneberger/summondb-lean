import SummonDB.IR.Aggregates.Core

namespace SummonDB

inductive Frame where
  | rows (start stop : Option Int)
  | range (start stop : Option ℚ)
  deriving Repr, DecidableEq, Hashable

inductive WindowFn where
  | rowNumber | rank | denseRank
  | lead (col offset : Nat) (fallback : Cell)
  | lag (col offset : Nat) (fallback : Cell)
  | aggregate (call : AggCall) (frame : Frame)
  deriving Repr, DecidableEq, Hashable

structure Window where
  partitionBy : List Nat := []
  order : List SortKey := []
  functions : List WindowFn
  deriving Repr, DecidableEq, Hashable

end SummonDB
