import SummonDB.Metadata.Cache.Transfer

namespace SummonDB.DAG.Transfer

private def commonPrefix : Graph → Graph → Nat
  | x :: xs, y :: ys => if x = y then commonPrefix xs ys + 1 else 0
  | _, _ => 0

private theorem commonPrefix_eq (g u : Graph) :
    g.take (commonPrefix g u) = u.take (commonPrefix g u) := by
  induction g generalizing u with
  | nil => simp [commonPrefix]
  | cons n g ih =>
    cases u with
    | nil => simp [commonPrefix]
    | cons k u =>
      by_cases h : n = k <;> simp [commonPrefix, h, ih u]

def sharedLength (g u : Graph) : Nat := commonPrefix g.reverse u.reverse

theorem sharedLength_eq (g u : Graph) :
    g.drop (g.length - sharedLength g u) = u.drop (u.length - sharedLength g u) := by
  simpa only [List.take_reverse, List.reverse_inj, sharedLength] using
    commonPrefix_eq g.reverse u.reverse

private theorem commonPrefix_append (xs ys zs : Graph) :
    xs.length ≤ commonPrefix (xs ++ ys) (xs ++ zs) := by
  induction xs with
  | nil => simp
  | cons n ns ih => simpa [commonPrefix] using ih

theorem sharedLength_append (xs ys tail : Graph) :
    tail.length ≤ sharedLength (xs ++ tail) (ys ++ tail) := by
  simpa [sharedLength] using commonPrefix_append tail.reverse xs.reverse ys.reverse

theorem changedLength_le (xs ys tail : Graph) :
    (ys ++ tail).length - sharedLength (xs ++ tail) (ys ++ tail) ≤ ys.length := by
  have h := sharedLength_append xs ys tail
  rw [List.length_append]
  omega

variable {α : Type} [Inhabited α]

def extend (p : Transfer α) (tail : List α) : Graph → List α
  | [] => tail
  | n :: ns =>
    let rest := extend p tail ns
    p (read rest) n :: rest

theorem extend_eq (p : Transfer α) (g u : Graph) :
    extend p (tabulate p u) g = tabulate p (g ++ u) := by
  induction g <;> simp [extend, tabulate, *]

def refresh (p : Transfer α) (g u : Graph) (cache : List α) : List α :=
  let k := sharedLength g u
  extend p (cache.drop (g.length - k)) (u.take (u.length - k))

theorem refresh_suffix (p : Transfer α) (g u : Graph) (cache : List α) :
    (refresh p g u cache).drop (u.length - sharedLength g u) =
      cache.drop (g.length - sharedLength g u) := by
  have aux (xs : Graph) (tail : List α) : (extend p tail xs).drop xs.length = tail := by
    induction xs <;> simp [extend, *]
  have h := aux (u.take (u.length - sharedLength g u))
    (cache.drop (g.length - sharedLength g u))
  simpa only [List.length_take, Nat.min_eq_left (Nat.sub_le _ _)] using h

theorem refresh_eq (p : Transfer α) (g u : Graph) (cache : List α)
    (hc : cache = tabulate p g) : refresh p g u cache = tabulate p u := by
  unfold refresh
  dsimp only
  rw [hc, ← tabulate_drop, sharedLength_eq, extend_eq, List.take_append_drop]

end SummonDB.DAG.Transfer
