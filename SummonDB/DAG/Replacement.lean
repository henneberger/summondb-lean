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

structure Expansion where
  apply : Graph → Node → Replacement
  sound : ∀ db g n, (apply g n).result db g = n.exec db (read (tables db g))

def Expansion.rebuild (r : Expansion) (atId : Option Nat) : Graph → Rebuild
  | [] => ⟨[], id⟩
  | n :: g =>
    let b := r.rebuild atId g
    let node := n.mapRefs b.translate
    b.prepend (if atId.all (· == g.length) then r.apply b.graph node else .keep node)

theorem Expansion.correct (r : Expansion) (db : DB) (atId : Option Nat) (g : Graph) (i : Nat) :
    let b := r.rebuild atId g
    read (tables db b.graph) (b.translate i) = read (tables db g) i := by
  induction g generalizing i with
  | nil => rfl
  | cons n g ih =>
    let b := r.rebuild atId g
    let node := n.mapRefs b.translate
    let a := if atId.all (· == g.length) then r.apply b.graph node else Replacement.keep node
    cases i with
    | succ i =>
      exact (read_append db a.nodes b.graph (b.translate i)).trans (ih i)
    | zero =>
      change a.result db b.graph = n.exec db (read (tables db g))
      have h : a.result db b.graph = node.exec db (read (tables db b.graph)) := by
        unfold a
        split
        · exact r.sound _ _ _
        · rfl
      rw [h]
      unfold node
      rw [mapRefs_exec]
      exact exec_congr _ _ _ _ (fun i _ => ih i)

end SummonDB.DAG
