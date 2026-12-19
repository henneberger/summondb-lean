import Mathlib.Data.List.Dedup
import SummonDB.DAG.Evaluation

namespace SummonDB.DAG

/-- Propagate demand backwards. Empty slots preserve relative offsets. -/
def older (live : List Nat) := live.filterMap fun i => match i with | 0 => none | j+1 => some j

def prune : Graph → List Nat → Graph
  | [], _ => []
  | n :: g, live =>
    let keep := if 0 ∈ live then n else Node.values [] []
    keep :: prune g (keep.refs ++ older live).dedup

theorem prune_correct (db : DB) (g : Graph) (live : List Nat) (i : Nat) (hi : i ∈ live) :
    read (tables db (prune g live)) i = read (tables db g) i := by
  induction g generalizing live i with
  | nil => rfl
  | cons n g ih =>
    rw [prune]
    cases i with
    | zero =>
      rw [if_pos hi]
      apply exec_congr
      intro j hj
      apply ih
      simp [hj]
    | succ i =>
      rw [tables_cons, tables_cons, read_cons, read_cons]
      apply ih
      rw [List.mem_dedup, List.mem_append]
      exact .inr (List.mem_filterMap.mpr ⟨i+1, hi, rfl⟩)

end SummonDB.DAG
