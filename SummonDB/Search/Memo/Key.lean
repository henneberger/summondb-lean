import SummonDB.Search.Memo

namespace SummonDB.DP

structure MemoKey (α κ : Type) where
  key : α → κ
  injective : Function.Injective key

namespace MemoKey
variable {α κ : Type}

def decEq [DecidableEq κ] (m : MemoKey α κ) : DecidableEq α := fun x y =>
  if h : m.key x = m.key y then isTrue (m.injective h) else isFalse fun e => h (congrArg m.key e)

def hashable [Hashable κ] (m : MemoKey α κ) : Hashable α where
  hash x := hash (m.key x)

theorem key_eq_iff (m : MemoKey α κ) {x y : α} : m.key x = m.key y ↔ x = y :=
  ⟨fun h => m.injective h, congrArg m.key⟩

theorem same_future (m : MemoKey α κ) {x y : α} (h : m.key x = m.key y)
    (next : α → List α) : next x = next y := congrArg next (m.injective h)

theorem same_score (m : MemoKey α κ) {x y : α} (h : m.key x = m.key y)
    (score : α → Nat) : score x = score y := congrArg score (m.injective h)

theorem same_unary (m : MemoKey α κ) {x y : α} (h : m.key x = m.key y)
    (step : α → α) : step x = step y := congrArg step (m.injective h)

end MemoKey
end SummonDB.DP
