import SummonDB.DAG.Traversal

namespace SummonDB.DAG

abbrev Transfer (α : Type) := (Nat → α) → Node → α

theorem derive_related {α β : Type} [Inhabited α] [Inhabited β]
    (left : Transfer α) (right : Transfer β) (R : α → β → Prop)
    (base : R default default)
    (preserve : ∀ a b, (∀ i, R (a i) (b i)) → ∀ n, R (left a n) (right b n))
    (g : Graph) (i : Nat) :
    R (read (tabulate left g) i) (read (tabulate right g) i) := by
  induction g generalizing i with
  | nil => exact base
  | cons n g ih =>
    cases i with
    | zero => exact preserve _ _ ih n
    | succ i => exact ih i

end SummonDB.DAG
