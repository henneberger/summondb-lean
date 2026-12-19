import SummonDB.DAG.Evaluation

namespace SummonDB.DAG.Reference

def lookup (db : DB) : Graph → Nat → Table
  | [], _ => []
  | n :: g, 0 => n.exec db (lookup db g)
  | _ :: g, i+1 => lookup db g i

theorem lookup_correct (db : DB) (g : Graph) (i : Nat) :
    lookup db g i = read (tables db g) i := by
  induction g generalizing i with
  | nil => rfl
  | cons n g ih =>
    cases i with
    | zero => rw [lookup, show lookup db g = read (tables db g) from funext ih]; rfl
    | succ i => exact ih i

theorem eval_correct (db : DB) (g : Graph) : lookup db g 0 = eval db g := lookup_correct db g 0

end SummonDB.DAG.Reference
