import SummonDB.DAG.Traversal

namespace SummonDB.DAG

variable {α : Type} [Inhabited α]

def tabulateAt (op : Nat → (Nat → α) → Node → α) : Graph → Nat → List α
  | [], _ => []
  | n :: g, i =>
    let tail := tabulateAt op g (i+1)
    op i (read tail) n :: tail

theorem tabulateAt_eq (op : Nat → (Nat → α) → Node → α) (spec : (Nat → α) → Node → α)
    (h : ∀ i get n, op i get n = spec get n) (g : Graph) (i : Nat) :
    tabulateAt op g i = tabulate spec g := by
  induction g generalizing i with
  | nil => rfl
  | cons n g ih => rw [tabulateAt, h, ih, tabulate]

end SummonDB.DAG
