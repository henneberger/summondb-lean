import SummonDB.DAG.Evaluation

namespace SummonDB.DAG

theorem mapRefs_exec (db : DB) (n : Node) (f : Nat → Nat) (get : Nat → Table) :
    (n.mapRefs f).exec db get = n.exec db (get ∘ f) := by cases n <;> rfl

def Node.shift (n : Node) := n.mapRefs Nat.succ

theorem shift_exec (db : DB) (n : Node) (a : Table) (xs : List Table) :
    n.shift.exec db (read (a :: xs)) = n.exec db (read xs) := by cases n <;> rfl

/-- Express an older instruction's operands relative to the current position. -/
def prior : Graph → Nat → Node
  | [], _ => .values [] []
  | n :: _, 0 => n.shift
  | _ :: g, i+1 => (prior g i).shift

theorem prior_exec (db : DB) (g : Graph) (i : Nat) :
    (prior g i).exec db (read (tables db g)) = read (tables db g) i := by
  induction g generalizing i with
  | nil => cases i <;> rfl
  | cons n g ih =>
    cases i with
    | zero => rw [prior, tables_cons, shift_exec]; rfl
    | succ i => rw [prior, tables_cons, shift_exec, ih, read_cons]

end SummonDB.DAG
