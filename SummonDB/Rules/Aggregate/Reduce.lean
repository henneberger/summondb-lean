import SummonDB.Rewrite.Expansion
import SummonDB.Semantics.Equivalence.Global

namespace SummonDB.DAG

/-- Peel arbitrary chains of order-only producers (`.sort _ 0 none _` and `.sortExchange _ _ _`)
from offset `i` inside `g`, returning the underlying permutation-equivalent offset. -/
def peelOrder : Graph → Nat → Nat
  | [], i => i
  | n :: g, 0 =>
    match n with
    | .sort _ 0 none j | .sortExchange _ _ j => peelOrder g j + 1
    | _ => 0
  | _ :: g, i + 1 => peelOrder g i + 1

theorem peelOrder_perm (db : DB) (g : Graph) (i : Nat) :
    (read (tables db g) i).Perm (read (tables db g) (peelOrder g i)) := by
  induction g generalizing i with
  | nil => exact .refl _
  | cons n g ih =>
    cases i with
    | zero =>
      cases n with
      | sort ks o f j =>
        cases o with
        | zero =>
          cases f with
          | none =>
            simp only [peelOrder, tables_cons, read_cons]
            exact (orderRows_perm ks (read (tables db g) j)).trans (ih j)
          | some _ => exact .refl _
        | succ _ => exact .refl _
      | sortExchange d ks j =>
        simp only [peelOrder, tables_cons, read_cons]
        exact (orderRows_perm ks (read (tables db g) j)).trans (ih j)
      | _ => exact .refl _
    | succ i =>
      simp only [peelOrder, tables_cons, read_cons]
      exact ih i


def aggregateReduceRule : Expansion where
  apply g n := match n with
    | .aggregate spec i =>
      if spec.isGlobal then .keep (.aggregate spec (peelOrder g i)) else .keep n
    | _ => .keep n
  sound := by
    intro db g n
    cases n <;> try rfl
    case aggregate spec i =>
      dsimp only
      split
      · next h => exact spec.run_perm_of_isGlobal h (peelOrder_perm db g i).symm
      · rfl

end SummonDB.DAG
