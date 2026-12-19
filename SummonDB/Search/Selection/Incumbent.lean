import Mathlib.Data.List.Dedup

namespace SummonDB.DP

variable {α : Type}

/-- Cache the score of the incumbent instead of repeatedly costing it. -/
def pick (c : α → Nat) : List α → α → Nat × α
  | [], x => (c x, x)
  | y :: ys, x =>
    let a := pick c ys x
    let v := c y
    if v < a.1 then (v, y) else a

end SummonDB.DP
