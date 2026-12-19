import SummonDB.Search.Exploration.Alternatives

import SummonDB.Search.Exploration

namespace SummonDB.Tests.Search.Alternatives

open DP

variable {α : Type}

theorem reaches_singleton (fs : List (α → α)) (x y : α) :
    Reaches (fs.map fun f a => [f a]) x y ↔ Path fs x y := by
  induction fs generalizing x with
  | nil => rfl
  | cons f fs ih => simp [Reaches, Path, ih]

private def options : List (Nat → List Nat) :=
  [fun _ => [4, 9, 4, 5], fun n => if n = 9 then [0, 1] else []]

private def full := choose id options 5 none

#guard full.plan == 0
#guard full.certificate.complete
#guard full.frontier == [5, 4, 9, 0, 1]
#guard full.certificate.totalGenerated == 6
#guard full.certificate.totalMemoHits == 2
#guard full.certificate.lowerBound == some 0
#guard (choose id options 5 (some 0)).plan == 5
#guard (choose id options 5 (some 1)).plan == 4
#guard (choose id options 5 (some 2)).certificate.lowerBound == none
#guard (choose id options 5 (some 3)).plan == 0
#guard !(choose id options 5 (some 3)).certificate.complete
#guard (choose id options 5 (some 5)).certificate.complete
#guard (choose id [fun _ => []] 3 none).plan == 3
#guard (choose (fun _ => 0) options 5 none).plan == 5

example (y : Nat) (h : Reaches options 5 y) : id full.plan ≤ id y :=
  choose_optimal id options 5 y h

end SummonDB.Tests.Search.Alternatives
