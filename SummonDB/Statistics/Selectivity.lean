import SummonDB.Statistics.Distributions

namespace SummonDB

def Stats.kept (s : Stats) (p : Pred) (n : Nat) : Nat :=
  match p with
  | .const true => n
  | .const false | .unknown => 0
  | _ => min n (n * s.selectivity p / 10000)

theorem Stats.kept_le (s : Stats) (p : Pred) (n : Nat) : s.kept p n ≤ n := by
  cases p with
  | unknown => simp [kept]
  | const b => cases b <;> simp [kept]
  | _ => exact Nat.min_le_left _ _

end SummonDB
