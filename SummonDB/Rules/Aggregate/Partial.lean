import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.Ring.Rat
import SummonDB.Semantics.Aggregates

namespace SummonDB

def partialTotals (e : Expr) (xs ys : Table) : Nat × ℚ :=
  let a := numbers e xs
  let b := numbers e ys
  (a.length + b.length, a.sum + b.sum)

theorem partialTotals_sound (e : Expr) (xs ys : Table) :
    partialTotals e xs ys = ((numbers e (xs ++ ys)).length, (numbers e (xs ++ ys)).sum) := by
  simp [partialTotals, numbers, List.sum_append]

def Aggregate.partition (a : Aggregate) (xs ys : Table) : Option ℚ :=
  match a with
  | .count => some ((SummonDB.count xs + SummonDB.count ys : Nat) : ℚ)
  | .sum e => Function.uncurry finishSum (partialTotals e xs ys)
  | .avg e => Function.uncurry finishAvg (partialTotals e xs ys)
  | f => f.eval (xs ++ ys)

theorem Aggregate.partition_sound (a : Aggregate) (xs ys : Table) :
    a.partition xs ys = a.eval (xs ++ ys) := by
  cases a <;> simp [partition, eval, partialTotals_sound, count_sound, SummonDB.avg, Function.uncurry]

/-- Algebraic partial-aggregation state supporting multi-partition combine for every
`Aggregate` operator, using `(nonNullCount, sum)` for `SUM` and `AVG`. -/
inductive AggState where
  | count (n : Nat)
  | total (n : Nat) (s : ℚ)
  | min (v : Option ℚ)
  | max (v : Option ℚ)
  deriving Repr, DecidableEq

namespace AggState

def empty : Aggregate → AggState
  | .count | .countExpr _ => .count 0
  | .sum _ | .avg _ => .total 0 0
  | .min _ => .min none
  | .max _ => .max none

def init (a : Aggregate) (xs : Table) : AggState :=
  match a with
  | .count => .count (SummonDB.count xs)
  | .countExpr e => .count (SummonDB.count (present e xs))
  | .sum e | .avg e =>
    let vs := numbers e xs
    .total vs.length vs.sum
  | .min e => .min (numbers e xs).min?
  | .max e => .max (numbers e xs).max?

def optCombine (f : ℚ → ℚ → ℚ) : Option ℚ → Option ℚ → Option ℚ
  | none, y => y
  | x, none => x
  | some a, some b => some (f a b)

def merge : AggState → AggState → AggState
  | .count a, .count b => .count (a + b)
  | .total na sa, .total nb sb => .total (na + nb) (sa + sb)
  | .min a, .min b => .min (optCombine Min.min a b)
  | .max a, .max b => .max (optCombine Max.max a b)
  | s, _ => s

def finish (a : Aggregate) (st : AggState) : Option ℚ :=
  match a, st with
  | .count, .count n | .countExpr _, .count n => some (n : ℚ)
  | .sum _, .total n s => finishSum n s
  | .avg _, .total n s => finishAvg n s
  | .min _, .min v => v
  | .max _, .max v => v
  | _, _ => none

private theorem optCombine_comm (f : ℚ → ℚ → ℚ) (hc : ∀ x y, f x y = f y x)
    (a b : Option ℚ) : optCombine f a b = optCombine f b a := by
  cases a <;> cases b <;> simp [optCombine, hc]

private theorem optCombine_assoc (f : ℚ → ℚ → ℚ) (ha : ∀ x y z, f (f x y) z = f x (f y z))
    (a b c : Option ℚ) : optCombine f (optCombine f a b) c = optCombine f a (optCombine f b c) := by
  cases a <;> cases b <;> cases c <;> simp [optCombine, ha]

private theorem foldl_combine_acc (f : ℚ → ℚ → ℚ) (ha : ∀ x y z, f (f x y) z = f x (f y z))
    (xs : List ℚ) (a b : ℚ) :
    xs.foldl f (f a b) = f a (xs.foldl f b) := by
  induction xs generalizing a b with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, ha, ih]

private theorem min?_append (xs ys : List ℚ) :
    (xs ++ ys).min? = optCombine Min.min xs.min? ys.min? := by
  cases xs with
  | nil => simp [optCombine]
  | cons x xs =>
    cases ys with
    | nil => simp [optCombine]
    | cons y ys =>
      simp only [List.cons_append, List.min?_cons', optCombine, List.foldl_append, List.foldl_cons]
      rw [foldl_combine_acc Min.min min_assoc ys (xs.foldl Min.min x) y]

private theorem max?_append (xs ys : List ℚ) :
    (xs ++ ys).max? = optCombine Max.max xs.max? ys.max? := by
  cases xs with
  | nil => simp [optCombine]
  | cons x xs =>
    cases ys with
    | nil => simp [optCombine]
    | cons y ys =>
      simp only [List.cons_append, List.max?_cons', optCombine, List.foldl_append, List.foldl_cons]
      rw [foldl_combine_acc Max.max max_assoc ys (xs.foldl Max.max x) y]

theorem init_nil (a : Aggregate) : init a [] = empty a := by
  cases a <;> rfl

theorem merge_empty_left (a : Aggregate) (xs : Table) :
    merge (empty a) (init a xs) = init a xs := by
  cases a <;> simp [empty, init, merge, optCombine]

theorem merge_empty_right (a : Aggregate) (xs : Table) :
    merge (init a xs) (empty a) = init a xs := by
  cases a with
  | count | countExpr _ | sum _ | avg _ => simp [empty, init, merge]
  | min e => cases h : (numbers e xs).min? <;> simp [empty, init, merge, optCombine, h]
  | max e => cases h : (numbers e xs).max? <;> simp [empty, init, merge, optCombine, h]

theorem init_append (a : Aggregate) (xs ys : Table) :
    init a (xs ++ ys) = merge (init a xs) (init a ys) := by
  cases a with
  | count => simp [init, merge, SummonDB.count]
  | countExpr e => simp [init, merge, SummonDB.count, present, List.filter_append]
  | sum e => simp [init, merge, numbers, List.sum_append]
  | avg e => simp [init, merge, numbers, List.sum_append]
  | min e => simp [init, merge, numbers, min?_append]
  | max e => simp [init, merge, numbers, max?_append]

theorem finish_init (a : Aggregate) (xs : Table) :
    finish a (init a xs) = a.eval xs := by
  cases a <;> rfl

theorem merge_comm_init (a : Aggregate) (xs ys : Table) :
    merge (init a xs) (init a ys) = merge (init a ys) (init a xs) := by
  cases a with
  | count | countExpr _ => simp [init, merge, Nat.add_comm]
  | sum _ | avg _ => simp [init, merge, Nat.add_comm, add_comm]
  | min _ => simp [init, merge, optCombine_comm Min.min min_comm]
  | max _ => simp [init, merge, optCombine_comm Max.max max_comm]

theorem merge_assoc_init (a : Aggregate) (xs ys zs : Table) :
    merge (merge (init a xs) (init a ys)) (init a zs) =
      merge (init a xs) (merge (init a ys) (init a zs)) := by
  rw [← init_append, ← init_append, ← init_append, ← init_append, List.append_assoc]

def combinePartitions (a : Aggregate) (ps : List Table) : AggState :=
  ps.foldl (fun acc p => merge acc (init a p)) (empty a)

private theorem foldl_init_acc (a : Aggregate) (ps : List Table) (xs : Table) :
    ps.foldl (fun acc p => merge acc (init a p)) (init a xs) = init a (xs ++ ps.flatten) := by
  induction ps generalizing xs with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldl_cons, List.flatten_cons, ← init_append, ih, List.append_assoc]

theorem combinePartitions_eq_init_flatten (a : Aggregate) (ps : List Table) :
    combinePartitions a ps = init a ps.flatten := by
  unfold combinePartitions
  rw [← init_nil a, foldl_init_acc, List.nil_append]

theorem multiPartition_sound (a : Aggregate) (ps : List Table) :
    finish a (combinePartitions a ps) = a.eval ps.flatten := by
  rw [combinePartitions_eq_init_flatten, finish_init]

end AggState

theorem sharedTotal_sound (e : Expr) (xs : Table) :
    AggState.finish (.avg e) (AggState.init (.sum e) xs) = (Aggregate.avg e).eval xs :=
  AggState.finish_init (.avg e) xs


theorem Aggregate.sum_scale (e : Expr) (k : ℚ) (xs : Table) :
    (Aggregate.sum (.mul e (.lit (.num k)))).eval xs =
      ((Aggregate.sum e).eval xs).map (· * k) := by
  have scale : numbers (.mul e (.lit (.num k))) xs = (numbers e xs).map (· * k) := by
    unfold numbers
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have point : ((e.mul (.lit (.num k))).eval x).number? =
          (e.eval x).number?.map (· * k) := by
        simp only [Expr.eval, Cell.arith]
        cases (e.eval x).number? <;> rfl
      simp only [List.filterMap_cons, point, ih]
      cases (e.eval x).number? <;> rfl
  have dist (ys : List ℚ) : (ys.map (· * k)).sum = ys.sum * k := by
    induction ys with
    | nil => simp
    | cons y ys ih => simp [ih,add_mul]
  simp [Aggregate.eval, scale, finishSum, dist]
  split <;> simp

end SummonDB
