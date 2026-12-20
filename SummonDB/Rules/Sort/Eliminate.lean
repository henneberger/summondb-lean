import SummonDB.Rewrite.Expansion
import SummonDB.DAG.Inputs

namespace SummonDB.DAG

private def orderedInput (g : Graph) (i : Nat) (keys : List SortKey) : Bool :=
  match prior g i with
  | .values _ rows => orderRows keys rows == rows
  | .union true a b =>
    match prior g a, prior g b with
    | .values _ xs, .values _ ys => orderRows keys (xs ++ ys) == xs ++ ys
    | _, _ => false
  | _ => false

private theorem orderedInput_sound (db : DB) (g : Graph) (i : Nat) (keys : List SortKey)
    (h : orderedInput g i keys = true) :
    orderRows keys (read (tables db g) i) = read (tables db g) i := by
  unfold orderedInput at h
  rw [← prior_exec db g i]
  split at h
  · next _ _ hi => rw [hi]; exact eq_of_beq h
  · next a b hi =>
    rw [hi]
    change orderRows keys (read (tables db g) a ++ read (tables db g) b) =
      read (tables db g) a ++ read (tables db g) b
    split at h
    · next _ _ _ _ ha hb =>
      rw [← prior_exec db g a, ← prior_exec db g b, ha, hb]
      exact eq_of_beq h
    · contradiction
  · contradiction

def sortElimRule : Expansion where
  apply g n := match n with
    | .sort keys o f i =>
      if orderedInput g i keys then
        if o = 0 ∧ f = none then .bypass i else .keep (.sort [] o f i)
      else .keep n
    | _ => .keep n
  sound db g n := by
    cases n with
    | sort keys o f i =>
      dsimp only
      split
      · next h =>
        simp only [Node.exec, orderedInput_sound db g i keys h]
        split
        · next hf => obtain ⟨rfl, rfl⟩ := hf; rfl
        · rfl
      · rfl
    | _ => rfl

end SummonDB.DAG
