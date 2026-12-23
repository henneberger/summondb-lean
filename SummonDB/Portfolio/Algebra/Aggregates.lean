/- Port of ~/orchiddb/cypher-lean @ 42a2cfa, CypherLean/Factorization/Aggregates.lean. -/
import SummonDB.Portfolio.Algebra.Groups

namespace SummonDB.Portfolio.Algebra

variable {V : Type} (total : List V → V)

def summaries {A K : Type} [DecidableEq K] (key : A → K) (value : A → V)
    (fallback : A) (xs : List A) : List (K × V) :=
  (groupBy key xs).map fun g => (key (g.headD fallback), total (g.map value))

theorem append_total (flatten : ∀ gs : List (List V), total (gs.map total) = total gs.flatten)
    {a b c d : List V}
    (h : total a = total b) (k : total c = total d) : total (a ++ c) = total (b ++ d) := by
  have f (xs ys : List V) : total (xs ++ ys) = total [total xs,total ys] := by
    simpa using (flatten [xs,ys]).symm
  rw [f a c,f b d,h,k]

/-- Replace each group by its subtotal when the contribution respects the fold. -/
theorem compress {A K : Type} [DecidableEq K] (key : A → K) (value : A → V) (fallback : A)
    (flatten : ∀ gs : List (List V), total (gs.map total) = total gs.flatten)
    (permute : ∀ {a b : List V}, a.Perm b → total a = total b)
    (f : K → V → List V)
    (add : ∀ k ys, total (f k (total ys)) = total (ys.flatMap (f k)))
    (xs : List A) :
    total ((summaries total key value fallback xs).flatMap fun x => f x.1 x.2) =
      total (xs.flatMap fun x => f (key x) (value x)) := by
  cases xs with
  | nil => simp [summaries,groupBy]
  | cons x xs =>
    let p := fun y : A => decide (key y = key x)
    let g := x :: xs.filter p
    let rest := xs.filter fun y => !p y
    let use := fun a : A => f (key a) (value a)
    have perm : (g ++ rest).Perm (x :: xs) := List.Perm.cons _ (List.filter_append_perm p xs)
    have tail := compress key value fallback flatten permute f add rest
    have one : total (f (key x) (total (g.map value))) =
        total (g.flatMap use) := by
      have same : g.flatMap use = (g.map value).flatMap (f (key x)) := by
        rw [List.flatMap_map]
        rw [List.flatMap_def,List.flatMap_def]
        apply congrArg List.flatten
        apply List.map_congr_left
        intro y hy
        have he : key y = key x := by
          rcases List.mem_cons.mp hy with rfl | hp
          · rfl
          · exact of_decide_eq_true (List.mem_filter.mp hp).2
        simp [use,he]
      rw [same,← add]
    refine Eq.trans ?_ (permute (perm.flatMap_right use))
    rw [List.flatMap_append]
    change total ((summaries total key value fallback (x :: xs)).flatMap _) = _
    unfold summaries
    rw [groupBy,List.map_cons,List.flatMap_cons]
    exact append_total total flatten one tail
termination_by xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem combine {A B C : Type} (flatten : ∀ gs : List (List V), total (gs.map total) = total gs.flatten)
    (xs : List A) (l : A → List B) (r : A → List C) (a : B → V) (b : C → V)
    (step : ∀ x ∈ xs, total ((l x).map a) = total ((r x).map b)) :
    total ((xs.flatMap l).map a) = total ((xs.flatMap r).map b) := by
  rw [List.map_flatMap,List.map_flatMap,List.flatMap_def,List.flatMap_def,
    ← flatten,← flatten,List.map_map,List.map_map]
  exact congrArg total (List.map_congr_left step)

def meanStats {A : Type} (sum : List A → A) (values : List (Option A)) :=
  let present := values.filterMap id
  (sum present, present.length)

def finishMean {A N : Type} (count : Nat → N) (zero : N → Bool) (divide : A → N → Option A)
    (stats : A × Nat) : Option A :=
  if zero (count stats.2) then none else divide stats.1 (count stats.2)

theorem finishMean_sound {A N : Type} (sum : List A → A) (count : Nat → N)
    (zero : N → Bool) (divide : A → N → Option A) (avg : List A → Option A)
    (law : ∀ xs, avg xs = if zero (count xs.length) then none else divide (sum xs) (count xs.length))
    (values : List (Option A)) :
    finishMean count zero divide (meanStats sum values) = avg (values.filterMap id) :=
  (law _).symm

end SummonDB.Portfolio.Algebra
