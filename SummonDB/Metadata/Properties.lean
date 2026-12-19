import SummonDB.Metadata.Cache.Transfer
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
  derive := Transfer.pair p.derive q.derive
  requires db := p.requires db ∧ q.requires db
  holds a t := p.holds a.1 t ∧ q.holds a.2 t
  empty := ⟨p.empty, q.empty⟩
  sound db h _ b hab n :=
    ⟨p.sound db h.1 _ b (fun i => (hab i).1) n,
     q.sound db h.2 _ b (fun i => (hab i).2) n⟩

theorem read_prod (p : Property α) (q : Property β) (g : Graph) (i : Nat) :
    read (tabulate (p.prod q).derive g) i =
      (read (tabulate p.derive g) i, read (tabulate q.derive g) i) :=
  Transfer.read_pair p.derive q.derive g i

end Property
end SummonDB.DAG
