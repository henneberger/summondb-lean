import SummonDB.DAG.Replacement.Core

namespace SummonDB.DAG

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
