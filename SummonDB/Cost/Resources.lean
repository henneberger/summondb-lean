import SummonDB.Statistics.Distributions

namespace SummonDB

structure Weights where
  scan : Nat := 1
  scalar : Nat := 1
  emitRow : Nat := 1
  pair : Nat := 2

structure Estimate where
  stats : PlanStats
  cost : Nat
  deriving Repr

def Estimate.rows (e : Estimate) := e.stats.rows

instance : Inhabited Estimate := ⟨⟨default,0⟩⟩

end SummonDB
