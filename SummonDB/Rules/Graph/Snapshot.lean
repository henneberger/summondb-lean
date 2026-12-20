import SummonDB.Rules.Graph.Pruning
import SummonDB.Metadata.Properties
import SummonDB.DAG.Inputs
import SummonDB.Semantics.NullLaws
import SummonDB.Rewrite.Expansion

namespace SummonDB.Rules.Graph.Snapshot
open SummonDB.DAG

/-! Structural certificates for graph inputs. All facts apply to arbitrary
database snapshots. No reachability result is evaluated in the planner. -/

def width (g : Graph) (i : Nat) := read (tabulate rowWidthProperty.derive g) i

def excludes (g : Graph) (i : Nat) (p : Pred) : Bool :=
  match read (tabulate rowPredProperty.derive g) i with
  | none => false
  | some fact => predUnsatisfiable (.and fact p)

theorem excludes_sound (db : DB) (g : Graph) (i : Nat) (p : Pred)
    (h : excludes g i p) (a : Row) (ha : a ∈ read (tables db g) i) : test p a = false := by
  unfold excludes at h
  split at h
  · cases h
  · next fact hf =>
    have hm := rowPredProperty.correct db trivial g i fact hf a ha
    have hu := predUnsatisfiable_sound _ h a
    rwa [test_and, hm, Bool.true_and] at hu

/-- Branch-local postings can be concatenated when the opposite token is
impossible on each branch. No disjointness of row identities is required. -/
theorem splitHits (db : DB) (g : Graph) (l r : Nat) (p q : Pred)
    (hl : excludes g l q) (hr : excludes g r p) :
    let xs := read (tables db g) l
    let ys := read (tables db g) r
    xs.filter (test p) ++ ys.filter (test q) = (xs ++ ys).filter (test (.or p q)) := by
  dsimp only
  rw [List.filter_append]
  congr 1
  · apply List.filter_congr
    intro a ha
    simp [Pred.test_or, excludes_sound db g l q hl a ha]
  · apply List.filter_congr
    intro a ha
    simp [Pred.test_or, excludes_sound db g r p hr a ha]

end SummonDB.Rules.Graph.Snapshot
