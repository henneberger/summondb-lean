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

end SummonDB.DAG
