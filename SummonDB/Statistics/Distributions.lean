import SummonDB.IR.Relational.Node

namespace SummonDB

structure ColumnStats where
  distinct : Option Nat := none
  lower : Option ℚ := none
  upper : Option ℚ := none

/-- Cost-only state propagated along DAG edges. An unknown origin never supplies a
    rewrite premise. A missing column list indicates an unknown output width. -/
structure PlanStats where
  rows : Nat := 0
  origins : Option (List (Option (String × Nat))) := none
  bindings : List (Nat × Cell) := []
  identitySource : Option String := none
  rowBytes : Option Nat := none
  deriving Repr, DecidableEq, Inhabited

structure Stats where
  rows : String → Nat
  columns : String → Nat → ColumnStats := fun _ _ => {}
  /-- Estimated fraction kept, in basis points. -/
  selectivity : Pred → Nat := fun _ => 5000
  refine : Option ((Nat → PlanStats) → DAG.Node → Nat → PlanStats) := none

end SummonDB
