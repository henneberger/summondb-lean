import SummonDB.DAG.Replacement
import SummonDB.DAG.Equivalence.Outputs

namespace SummonDB.DAG

/-- Node-level rewrite whose replacement preserves bag (multiset) equivalence. -/
structure BagExpansion where
  apply : Graph → Node → Replacement
  sound : ∀ db g n, BagEq ((apply g n).result db g) (n.exec db (read (tables db g)))

/-- Bottom-up rebuild using a bag-preserving `BagExpansion`. -/
def BagExpansion.rebuildGraph (r : BagExpansion) (atId : Option Nat) : Graph → Rebuild
  | [] => ⟨[], id⟩
  | n :: g =>
    let b := r.rebuildGraph atId g
    let node := n.mapRefs b.translate
    b.prepend (if atId.all (· == g.length) then r.apply b.graph node else .keep node)

theorem BagExpansion.correct (r : BagExpansion) (db : DB) (atId : Option Nat) (g : Graph)
    (hbag : ∀ n ∈ g, n.preservesBag = true) (i : Nat) :
    let b := r.rebuildGraph atId g
    BagEq (read (tables db b.graph) (b.translate i)) (read (tables db g) i) := by
  induction g generalizing i with
  | nil => exact BagEq.refl _
  | cons n g ih =>
    have hn : n.preservesBag = true := hbag n (by simp)
    have hg : ∀ m ∈ g, m.preservesBag = true := fun m hm => hbag m (by simp [hm])
    let b := r.rebuildGraph atId g
    let node := n.mapRefs b.translate
    let a := if atId.all (· == g.length) then r.apply b.graph node else Replacement.keep node
    cases i with
    | succ i =>
      change BagEq (read (tables db (a.nodes ++ b.graph)) (b.translate i + a.nodes.length))
        (read (tables db g) i)
      rw [read_append db a.nodes b.graph (b.translate i)]
      exact ih hg i
    | zero =>
      change BagEq (a.result db b.graph) (n.exec db (read (tables db g)))
      have h1 : BagEq (a.result db b.graph) (node.exec db (read (tables db b.graph))) := by
        unfold a
        split
        · exact r.sound _ _ _
        · exact BagEq.refl _
      have h2 : node.exec db (read (tables db b.graph)) =
          n.exec db (fun j => read (tables db b.graph) (b.translate j)) := by
        unfold node
        rw [mapRefs_exec]
        rfl
      rw [h2] at h1
      exact BagEq.trans h1 (Node.exec_bag_congr db n hn _ _ (fun j _ => ih hg j))

/-- Rebuild a `MultiRoot` with a `BagExpansion` when all nodes in the graph preserve bag equivalence. -/
def BagExpansion.rebuild (r : BagExpansion) (atId : Option Nat) (m : MultiRoot) : MultiRoot :=
  if m.graph.all Node.preservesBag then
    let b := r.rebuildGraph atId m.graph
    ⟨b.graph, m.roots.map b.translate⟩
  else m

theorem BagExpansion.rebuild_refines (r : BagExpansion) (atId : Option Nat) (m : MultiRoot) :
    Refines (fun _ => True) .bag (r.rebuild atId m) m := by
  unfold rebuild
  split
  · next hall =>
    have hbag : ∀ n ∈ m.graph, n.preservesBag = true := by
      simpa [List.all_eq_true] using hall
    refine Refines.of_roots_rel (by simp) fun k ha hb db _ => ?_
    simp only [List.getElem_map]
    exact r.correct db atId m.graph hbag m.roots[k]
  · exact Refines.refl _ _ _

/-- Multi-root pass preserving bag (multiset) equivalence across all roots. -/
structure BagPass where
  name : String
  run : MultiRoot → MultiRoot
  preserves : ∀ m, Refines (fun _ => True) .bag (run m) m

def BagExpansion.toBagPass (r : BagExpansion) (name : String) (atId : Option Nat := none) :
    BagPass where
  name := name
  run := r.rebuild atId
  preserves := r.rebuild_refines atId

end SummonDB.DAG
