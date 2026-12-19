import SummonDB.Metadata.Derivation

namespace SummonDB.DAG.Transfer

variable {α β : Type} [Inhabited α] [Inhabited β]

def pair (p : Transfer α) (q : Transfer β) : Transfer (α × β) :=
  fun get n => (p (Prod.fst ∘ get) n, q (Prod.snd ∘ get) n)

theorem read_pair (p : Transfer α) (q : Transfer β) (g : Graph) (i : Nat) :
    read (tabulate (pair p q) g) i =
      (read (tabulate p g) i, read (tabulate q g) i) := by
  have fst := derive_related (pair p q) p (fun a b => a.1 = b) rfl (by
    intro a b h n
    exact congrArg (fun f => p f n) (show Prod.fst ∘ a = b from funext h)) g i
  have snd := derive_related (pair p q) q (fun a b => a.2 = b) rfl (by
    intro a b h n
    exact congrArg (fun f => q f n) (show Prod.snd ∘ a = b from funext h)) g i
  exact Prod.ext fst snd

theorem map_pair_fst (p : Transfer α) (q : Transfer β) (g : Graph) :
    (tabulate (pair p q) g).map Prod.fst = tabulate p g := by
  induction g with
  | nil => rfl
  | cons n g ih =>
    have he : Prod.fst ∘ read (tabulate (pair p q) g) = read (tabulate p g) :=
      funext fun i => congrArg Prod.fst (read_pair p q g i)
    rw [tabulate, List.map_cons, ih]
    exact congrArg (fun f => p f n :: tabulate p g) he

end SummonDB.DAG.Transfer
