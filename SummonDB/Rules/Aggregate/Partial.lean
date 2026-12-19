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

end SummonDB
