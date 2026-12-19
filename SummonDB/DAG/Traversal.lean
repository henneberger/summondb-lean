import SummonDB.DAG.Core

namespace SummonDB.DAG

def read {α : Type} [Inhabited α] (xs : List α) (i : Nat) := xs[i]?.getD default

/-- Materialize each instruction once. Consumers look up the stored result. -/
def tabulate {α : Type} [Inhabited α] (step : (Nat → α) → Node → α) : Graph → List α
  | [] => []
  | n :: g =>
    let cache := tabulate step g
    step (read cache) n :: cache

theorem tabulate_length {α : Type} [Inhabited α] (f : (Nat → α) → Node → α) (g : Graph) :
    (tabulate f g).length = g.length := by
  induction g <;> simp_all [tabulate]

theorem read_cons {α : Type} [Inhabited α] (a : α) (xs : List α) (i : Nat) :
    read (a :: xs) (i+1) = read xs i := rfl

theorem tabulate_drop {α : Type} [Inhabited α] (f : (Nat → α) → Node → α)
    (g : Graph) (k : Nat) :
    tabulate f (g.drop k) = (tabulate f g).drop k := by
  induction g generalizing k with
  | nil => cases k <;> rfl
  | cons _ g ih =>
    cases k with
    | zero => rfl
    | succ k => simpa [tabulate] using ih k

end SummonDB.DAG
