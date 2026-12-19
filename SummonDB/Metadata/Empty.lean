import SummonDB.Metadata.Cardinality

namespace SummonDB.DAG

private def requiredPredicate : Node → Option Pred
  | .filter p _ | .calc p _ _ | .join .inner p _ _ | .join .semi p _ _
  | .correlate .inner p _ _ _ | .correlate .semi p _ _ _ => some p
  | _ => none

private theorem empty_of_unsat (db : DB) (get : Nat → Table) (n : Node) (p : Pred)
    (hp : requiredPredicate n = some p) (h : ∀ r, test p r = false) :
    n.exec db get = [] := by
  have hf : ∀ (x : Row) (ys : Table), ys.filter (fun y => test p (x ++ y)) = [] :=
    fun _ _ => by simp [List.filter_eq_nil_iff, h]
  cases n with
  | filter q i | «calc» q _ i =>
    change some q = some p at hp
    cases hp
    simp [Node.exec, List.filter_eq_nil_iff, h]
  | join k q i j =>
    cases k <;> simp [requiredPredicate] at hp
    all_goals subst q; simp [Node.exec, joinRows, limitRows, hf, List.filter_eq_nil_iff, h]
  | correlate k q fetch i j =>
    cases k <;> simp [requiredPredicate] at hp
    all_goals subst q; cases fetch <;> simp [Node.exec, joinRows, limitRows, hf, extend, List.filter_eq_nil_iff, h]
  | _ => cases hp

def refinedCardProperty (unsat : Pred → Bool)
    (cert : ∀ p, unsat p = true → ∀ r, test p r = false) : Property CardBound where
  derive a n :=
    if (requiredPredicate n).any unsat then CardBound.exact 0
    else Node.cardBound TableBounds.none a n
  holds := CardBound.holds
  empty := CardBound.holds_default []
  sound := by
    intro db _ a b hab n
    split
    · next h =>
      cases hp : requiredPredicate n with
      | none => simp [hp] at h
      | some p =>
        simp [hp] at h
        rw [empty_of_unsat db b n p hp (cert p h)]
        exact CardBound.holds_exact []
    · exact Node.cardBound_sound _ db (TableBounds.holds_none db) a b hab n

end SummonDB.DAG
