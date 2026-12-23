/- Port of ~/orchiddb/cypher-lean @ 42a2cfa, CypherLean/Factorization/Multiplicity.lean. -/
import SummonDB.Portfolio.Algebra.ListSum
import SummonDB.Portfolio.Algebra.Groups

namespace SummonDB.Portfolio.Algebra

theorem sumPerm {xs ys : List Nat} (h : xs.Perm ys) : xs.sum = ys.sum :=
  h.sum_eq

theorem weightedSum {A K : Type} [DecidableEq K] (defaultRow : A) (k : A → K) (f : K → Nat)
    (xs : List A) :
    ((groupBy k xs).map fun g =>
      g.length * f (k (g.headD defaultRow))).sum = (xs.map fun x => f (k x)).sum := by
  cases xs with
  | nil => simp [groupBy]
  | cons x xs =>
    let p := fun y => decide (k y = k x)
    have tail := weightedSum defaultRow k f (xs.filter fun y => !p y)
    have same : ((xs.filter p).map fun y => f (k y)).sum = (xs.filter p).length * f (k x) := by
      have const : (xs.filter p).map (fun y => f (k y)) =
          (xs.filter p).map (fun _ => f (k x)) :=
        List.map_congr_left fun _ hy => congrArg f (of_decide_eq_true (List.mem_filter.mp hy).2)
      rw [const, List.map_const', List.sum_replicate, Nat.nsmul_eq_mul]
    have part := sumPerm ((List.filter_append_perm p xs).map fun y => f (k y))
    rw [List.map_append,sumAppend,same] at part
    rw [groupBy,List.map_cons,List.sum_cons,tail,List.map_cons,List.sum_cons,← part]
    simp [p,Nat.add_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

termination_by xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

def weightedPairs {A B : Type} (l : List A) (r : List B) (hit : A → B → Bool) :=
  l.flatMap fun a => (r.filter (hit a)).map (a,·)

theorem weightedPairs_sum {A B X Y K L : Type} (xs : List X) (ys : List Y)
    (left : List (A × Nat)) (right : List (B × Nat))
    (lk : A → K) (rk : B → L) (xk : X → K) (yk : Y → L) (hit : K → L → Bool)
    (hl : ∀ f : K → Nat, (left.map fun a => a.2 * f (lk a.1)).sum = (xs.map fun a => f (xk a)).sum)
    (hr : ∀ f : L → Nat, (right.map fun a => a.2 * f (rk a.1)).sum = (ys.map fun a => f (yk a)).sum) :
    ((weightedPairs left right fun a b => hit (lk a.1) (rk b.1)).map
      fun p => p.1.2 * p.2.2).sum =
    (xs.map fun a => (ys.map fun b => if hit (xk a) (yk b) then 1 else 0).sum).sum := by
  let f := fun k => (ys.map fun b => if hit k (yk b) then 1 else 0).sum
  rw [← hl f]
  have inner (a : A × Nat) :
      (((right.filter (fun b => hit (lk a.1) (rk b.1))).map (a,·)).map (fun p => p.1.2 * p.2.2)).sum =
      a.2 * f (lk a.1) := by
    unfold f
    rw [← hr (fun y => if hit (lk a.1) y then 1 else 0)]
    clear hr
    induction right with
    | nil => simp
    | cons b bs ih =>
      cases h : hit (lk a.1) (rk b.1) <;>
        simp only [List.filter_cons,h,ite_true,Bool.false_eq_true,ite_false,List.map_cons,
          List.sum_cons,Nat.mul_one,Nat.mul_zero,Nat.zero_add,Nat.mul_add,ih]
  unfold weightedPairs
  clear hl
  induction left with
  | nil => rfl
  | cons a as ih =>
    rw [List.flatMap_cons,List.map_append,sumAppend,inner,ih,List.map_cons,List.sum_cons]

/-- Key histogram. Equality for grouping is separate from the join test. -/
def histogram {K : Type} [DecidableEq K] (keys : List K) :=
  (groupBy id keys).filterMap fun g => g.head?.map fun k => (k,g.length)

theorem histogram_sound {K : Type} [DecidableEq K] (keys : List K) (f : K → Nat) :
    ((histogram keys).map fun p => p.2 * f p.1).sum = (keys.map f).sum := by
  cases keys with
  | nil => simp [histogram,groupBy]
  | cons x xs =>
    refine Eq.trans ?_ (weightedSum x id f (x::xs))
    unfold histogram
    generalize groupBy id (x::xs) = gs
    induction gs with
    | nil => rfl
    | cons g gs ih => cases g <;> simp [ih]

def countMatches {K L : Type} (left : List (K × Nat)) (right : List (L × Nat))
    (hit : K → L → Bool) :=
  ((weightedPairs left right fun a b => hit a.1 b.1).map fun p => p.1.2 * p.2.2).sum

theorem countMatches_sound {K L : Type} [DecidableEq K] [DecidableEq L]
    (xs : List K) (ys : List L) (hit : K → L → Bool) :
    countMatches (histogram xs) (histogram ys) hit =
      (xs.map fun a => (ys.map fun b => if hit a b then 1 else 0).sum).sum :=
  weightedPairs_sum xs ys (histogram xs) (histogram ys) id id id id hit
    (histogram_sound xs) (histogram_sound ys)

end SummonDB.Portfolio.Algebra
