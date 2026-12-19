import Mathlib.Data.List.Dedup

namespace SummonDB.DP

variable {α : Type}

def rankedByCost (c : α → Nat) (xs : List α) :=
  (xs.map fun x => (c x, x)).mergeSort (fun a b => a.1 ≤ b.1)

def beam (c : α → Nat) (width : Nat) (xs : List α) :=
  ((rankedByCost c xs).take width).map Prod.snd

end SummonDB.DP
