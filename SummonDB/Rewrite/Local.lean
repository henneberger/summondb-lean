import SummonDB.DAG.Evaluation

namespace SummonDB.DAG

structure Local where
  apply : Graph → Node → Node
  sound : ∀ db g n, (apply g n).exec db (read (tables db g)) =
    n.exec db (read (tables db g))

def Local.visit (r : Local) : Graph → Graph
  | [] => []
  | n :: g =>
    let out := r.visit g
    r.apply out n :: out

theorem Local.correct (r : Local) (db : DB) (g : Graph) :
    tables db (r.visit g) = tables db g := by
  induction g with
  | nil => rfl
  | cons n g ih => rw [visit, tables_cons, r.sound, ih, tables_cons]

/-- Limit a rewrite to one producer, numbered from the oldest instruction. -/
def Local.atIndex (r : Local) (i : Nat) : Local where
  apply g n := if g.length = i then r.apply g n else n
  sound := by
    intro db g n
    split
    · exact r.sound db g n
    · rfl

end SummonDB.DAG
