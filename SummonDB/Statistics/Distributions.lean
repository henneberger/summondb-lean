import SummonDB.Metadata.Cardinality.Bounds

namespace SummonDB

structure ColumnStats where
  distinct : Option Nat := none
  lower : Option ℚ := none
  upper : Option ℚ := none

/-- Node-local costs from observed storage and update activity. -/
structure ObservedCost where
  readBytes : Option Nat := none
  fragments : Nat := 0
  straggler : Nat := 0
  stateBytes : Nat := 0
  changes : Nat := 0
  deriving Repr, DecidableEq, Inhabited

structure RowSample where
  data : Table
  complete : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- Cost-only state propagated along DAG edges. An unknown origin never supplies a
    rewrite premise. A missing column list indicates an unknown output width. -/
structure PlanStats where
  rows : Nat := 0
  origins : Option (List (Option (String × Nat))) := none
  bindings : List (Nat × Cell) := []
  colNdvs : List (Nat × Nat) := []
  identitySource : Option String := none
  rowBytes : Option Nat := none
  sample : Option RowSample := none
  uncertainty : Option CardBound := none
  observed : ObservedCost := {}
  deriving Repr, DecidableEq, Inhabited

structure Stats where
  rows : String → Nat
  columns : String → Nat → ColumnStats := fun _ _ => {}
  /-- Estimated fraction kept, in basis points. -/
  selectivity : Pred → Nat := fun _ => 5000
  refine : Option ((Nat → PlanStats) → DAG.Node → Nat → PlanStats) := none

end SummonDB
