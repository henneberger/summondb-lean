import SummonDB.Metadata.Derivation
import SummonDB.DAG.Evaluation

namespace SummonDB.DAG

structure Property (α : Type) [Inhabited α] where
  derive : Transfer α
  holds : α → Table → Prop
  requires : DB → Prop := fun _ => True
  empty : holds default []
  sound : ∀ db, requires db → ∀ a b, (∀ i, holds (a i) (b i)) →
    ∀ n, holds (derive a n) (n.exec db b)

theorem Property.correct {α : Type} [Inhabited α] (p : Property α) (db : DB)
    (h : p.requires db) (g : Graph) (i : Nat) :
    p.holds (read (tabulate p.derive g) i) (read (tables db g) i) :=
  derive_related p.derive (Node.exec db) p.holds p.empty (p.sound db h) g i

namespace Property

variable {α β : Type} [Inhabited α] [Inhabited β]

def prod (p : Property α) (q : Property β) : Property (α × β) where
  derive get n := (p.derive (Prod.fst ∘ get) n, q.derive (Prod.snd ∘ get) n)
  requires db := p.requires db ∧ q.requires db
  holds a t := p.holds a.1 t ∧ q.holds a.2 t
  empty := ⟨p.empty, q.empty⟩
  sound db h _ b hab n :=
    ⟨p.sound db h.1 _ b (fun i => (hab i).1) n,
     q.sound db h.2 _ b (fun i => (hab i).2) n⟩

theorem read_prod (p : Property α) (q : Property β) (g : Graph) (i : Nat) :
    read (tabulate (p.prod q).derive g) i =
      (read (tabulate p.derive g) i, read (tabulate q.derive g) i) := by
  induction g generalizing i with
  | nil => rfl
  | cons n g ih =>
    cases i with
    | succ i => exact ih i
    | zero =>
      have h₁ : Prod.fst ∘ read (tabulate (p.prod q).derive g) = read (tabulate p.derive g) :=
        funext fun j => congrArg Prod.fst (ih j)
      have h₂ : Prod.snd ∘ read (tabulate (p.prod q).derive g) = read (tabulate q.derive g) :=
        funext fun j => congrArg Prod.snd (ih j)
      change (p.derive (Prod.fst ∘ read (tabulate (p.prod q).derive g)) n,
        q.derive (Prod.snd ∘ read (tabulate (p.prod q).derive g)) n) =
        (p.derive (read (tabulate p.derive g)) n, q.derive (read (tabulate q.derive g)) n)
      rw [h₁, h₂]

end Property
end SummonDB.DAG
