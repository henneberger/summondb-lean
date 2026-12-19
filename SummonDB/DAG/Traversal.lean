import SummonDB.DAG.Core

namespace SummonDB.DAG

def read {α : Type} [Inhabited α] (xs : List α) (i : Nat) := xs[i]?.getD default

/-- Materialize each instruction once. Consumers look up the stored result. -/
def tabulate {α : Type} [Inhabited α] (step : (Nat → α) → Node → α) : Graph → List α
  | [] => []
  | n :: g =>
    let cache := tabulate step g
    step (read cache) n :: cache

theorem read_cons {α : Type} [Inhabited α] (a : α) (xs : List α) (i : Nat) :
    read (a :: xs) (i+1) = read xs i := rfl

end SummonDB.DAG
