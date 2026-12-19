import SummonDB.DAG.Inputs

namespace SummonDB.DAG

structure Replacement where
  nodes : Graph
  output : Nat := 0

def Replacement.keep (n : Node) : Replacement := ⟨[n],0⟩
def Replacement.bypass (i : Nat) : Replacement := ⟨[],i⟩

def Replacement.result (a : Replacement) (db : DB) (tail : Graph) :=
  read (tables db (a.nodes ++ tail)) a.output

structure Rebuild where
  graph : Graph
  translate : Nat → Nat

def Rebuild.prepend (b : Rebuild) (a : Replacement) : Rebuild where
  graph := a.nodes ++ b.graph
  translate
    | 0 => a.output
    | i+1 => b.translate i + a.nodes.length

theorem read_append (db : DB) (xs ys : Graph) (i : Nat) :
    read (tables db (xs ++ ys)) (i + xs.length) = read (tables db ys) i := by
  induction xs with
  | nil => rfl
  | cons n xs ih => exact ih

theorem read_drop (db : DB) (g : Graph) (i : Nat) : eval db (g.drop i) = read (tables db g) i := by
  induction g generalizing i with
  | nil => cases i <;> rfl
  | cons n g ih => cases i with
    | zero => rfl
    | succ i => exact ih i

end SummonDB.DAG
