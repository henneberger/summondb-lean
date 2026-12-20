import SummonDB.IR.Predicates.Core

namespace SummonDB

inductive SearchMetric where
  | tokens (col : Nat) (terms : List String) (requireAll : Bool)
  | prefixes (col : Nat) (patterns : List String)
  | contains (col : Nat) (patterns : List String)
  | distance (cols : List Nat) (point : List ℚ) (radiusSquared : Option ℚ)
  | fields (col : Nat) (entries : List (String × Atom))
  | period (col : Nat) (start stop : Int)
  | sample (seed modulus : Nat)
  deriving Repr, DecidableEq, Hashable

structure SearchQuery where
  metric : SearchMetric
  residual : Pred := .const true
  fetch : Option Nat := none
  deriving Repr, DecidableEq, Hashable

end SummonDB
