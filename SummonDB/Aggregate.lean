import SummonDB.IR

namespace SummonDB

def count (xs : Table) := xs.foldl (fun n _ => n + 1) (0 : Nat)

theorem count_sound (xs : Table) : count xs = xs.length := by
  suffices ∀ n : Nat, xs.foldl (fun n _ => n + 1) n = n + xs.length by
    simp [count, this]
  induction xs with
  | nil => simp
  | cons r xs ih => intro n; rw [List.foldl_cons, ih, List.length_cons]; omega

def totals (e : Expr) (xs : Table) (a : Nat × Int) :=
  xs.foldl (fun acc r => (acc.1 + 1, acc.2 + e.eval r)) a

theorem totals_sound (e : Expr) (xs : Table) (n : Nat) (s : Int) :
    totals e xs (n,s) = (n + xs.length, s + (xs.map fun r => e.eval r).sum) := by
  induction xs generalizing n s with
  | nil => simp [totals]
  | cons r xs ih =>
    change totals e xs (n+1, s + e.eval r) = _
    rw [ih]
    simp [Int.add_assoc]
    omega

def avg (e : Expr) (xs : Table) : Option ℚ :=
  let a := totals e xs (0,0)
  if a.1 = 0 then none else some ((a.2 : ℚ) / a.1)

theorem avg_sound (e : Expr) (xs : Table) :
    avg e xs = if xs = [] then none else
      some (((xs.map fun r => e.eval r).sum : ℚ) / xs.length) := by
  simp [avg, totals_sound]

inductive Aggregate where
  | count
  | sum (e : Expr)
  | avg (e : Expr)
  deriving Repr

def Aggregate.eval (xs : Table) : Aggregate → Option ℚ
  | .count => some (SummonDB.count xs)
  | .sum e => some (totals e xs (0,0)).2
  | .avg e => SummonDB.avg e xs

theorem Aggregate.sum_sound (xs : Table) (e : Expr) :
    (Aggregate.sum e).eval xs = some (((xs.map fun r => e.eval r).sum : Int) : ℚ) := by
  simp [eval, totals_sound]

/-- Global aggregate root. Its output has a distinct type from integer tables. -/
structure AggregatePlan where
  funcs : List Aggregate
  input : Plan

def AggregatePlan.eval (db : DB) (q : AggregatePlan) :=
  q.funcs.map (Aggregate.eval (q.input.eval db))

theorem AggregatePlan.sound (q : AggregatePlan) (t : Plan) (h : Equivalent t q.input)
    (db : DB) : ({q with input := t} : AggregatePlan).eval db = q.eval db := by
  simp [eval, h db]

end SummonDB
