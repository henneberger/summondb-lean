import SummonDB.IR.Predicates.Core

namespace SummonDB

structure ColumnStats where
  distinct : Option Nat := none
  lower : Option ℚ := none
  upper : Option ℚ := none

structure Stats where
  rows : String → Nat
  columns : String → Nat → ColumnStats := fun _ _ => {}
  /-- Estimated fraction kept, in basis points. -/
  selectivity : Pred → Nat := fun _ => 5000

end SummonDB
