import SummonDB.DAG.MultiRoot

namespace SummonDB.DAG.MultiRoot


def first (m : MultiRoot) : Graph :=
  match m.roots with
  | [] => []
  | i :: _ => m.graph.drop i

theorem eval_first (db : DB) (m : MultiRoot) :
    DAG.eval db m.first = (m.eval db).headD [] := by
  cases m with
  | mk g roots =>
    cases roots with
    | nil => rfl
    | cons i _ => exact read_drop db g i

def trim (m : MultiRoot) : MultiRoot :=
  match m.roots with
  | [_] => .single m.first
  | _ => m

theorem trim_correct (db : DB) (m : MultiRoot) : m.trim.eval db = m.eval db := by
  unfold trim
  split
  · next h => rw [eval_single, eval_first]; simp [eval, evalRoots, h]
  · rfl

end SummonDB.DAG.MultiRoot
