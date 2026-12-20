import SummonDB.Rewrite.Registry.Core

namespace SummonDB.DAG

def interleaved (cap : Nat) : Expansion where
  apply _ n := match n with
    | .tableFunctionScan fn =>
      if fn.size ≤ cap then .keep (.values [.number] fn.run) else .keep n
    | _ => .keep n
  sound db g n := by
    split
    · split <;> rfl
    · rfl

def interleavedRule : Rule :=
  .ofExpansion ⟨"phys.interleaved-mstvf", "access", [.explore], 14,
    fun | .tableFunctionScan _ => true | _ => false⟩ (interleaved 4096)

end SummonDB.DAG
