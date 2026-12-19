namespace SummonDB

structure Weights where
  scan : Nat := 1
  scalar : Nat := 1
  emitRow : Nat := 1
  pair : Nat := 2

structure Estimate where
  rows : Nat
  cost : Nat
  deriving Repr

instance : Inhabited Estimate := ⟨⟨0,0⟩⟩

end SummonDB
