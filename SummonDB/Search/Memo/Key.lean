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

/-- Composing an injective key with another injective map yields an injective key. -/
def comp {κ' : Type} (m : MemoKey α κ) (f : κ → κ') (hf : Function.Injective f) :
    MemoKey α κ' where
  key := f ∘ m.key
  injective := hf.comp m.injective

/-- Policy-aware product key: combine a plan key and a policy/trait key when they jointly
    identify the search state. -/
def ofPair {κ₁ κ₂ : Type} (planKey : α → κ₁) (policyKey : α → κ₂)
    (hinj : ∀ x y, planKey x = planKey y → policyKey x = policyKey y → x = y) :
    MemoKey α (κ₁ × κ₂) where
  key x := (planKey x, policyKey x)
  injective := fun _ _ h =>
    have hp := Prod.mk.inj h
    hinj _ _ hp.1 hp.2

theorem same_schedule (m : MemoKey α κ) {x y : α} (h : m.key x = m.key y)
    (fs : List (α → List α)) : fs.map (· x) = fs.map (· y) :=
  congrArg (fun a => fs.map (· a)) (m.injective h)

/-- Under a fixed request, remaining schedule and policy context, equal memo keys preserve
    both future choices and price. -/
theorem same_future_and_price {ρ σ : Type} (m : MemoKey α κ) {x y : α}
    (h : m.key x = m.key y) (req : ρ) (sched : σ)
    (next : ρ → σ → α → List α) (price : ρ → α → Nat) :
    next req sched x = next req sched y ∧ price req x = price req y := by
  have heq := m.injective h
  exact ⟨congrArg (next req sched) heq, congrArg (price req) heq⟩

end MemoKey
end SummonDB.DP
