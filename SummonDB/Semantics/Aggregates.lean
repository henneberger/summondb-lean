import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Group.List.Basic
import SummonDB.Semantics.Ordering

namespace SummonDB

def count (xs : Table) := xs.length
theorem count_sound (xs : Table) : count xs = xs.length := rfl

def numbers (e : Expr) (xs : Table) := xs.filterMap fun r => (e.eval r).number?
def present (e : Expr) (xs : Table) := xs.filter fun r => e.eval r != .null

def finishAvg (n : Nat) (s : ℚ) : Option ℚ :=
  if n = 0 then none else some (s / n)

def finishSum (n : Nat) (s : ℚ) : Option ℚ :=
  if n = 0 then none else some s

def avg (e : Expr) (xs : Table) :=
  let vs := numbers e xs
  finishAvg vs.length vs.sum

theorem avg_sound (e : Expr) (xs : Table) :
    avg e xs = if numbers e xs = [] then none else
      some ((numbers e xs).sum / (numbers e xs).length) := by simp [avg, finishAvg]

def Aggregate.eval (xs : Table) : Aggregate → Option ℚ
  | .count => some (SummonDB.count xs)
  | .countExpr e => some (SummonDB.count (present e xs))
  | .sum e => finishSum (numbers e xs).length (numbers e xs).sum
  | .avg e => SummonDB.avg e xs
  | .min e => (numbers e xs).min?
  | .max e => (numbers e xs).max?

theorem Aggregate.sum_sound (xs : Table) (e : Expr) :
    (Aggregate.sum e).eval xs = if numbers e xs = [] then none else some (numbers e xs).sum := by
  simp [eval, finishSum]

def Aggregate.argument : Aggregate → Option Expr
  | .count => none
  | .countExpr e | .sum e | .avg e | .min e | .max e => some e

def distinctBy (eq : Row → Row → Bool) (rows : Table) :=
  rows.foldl (fun seen r => if seen.any (eq r) then seen else seen ++ [r]) []

def AggCall.run (call : AggCall) (t : Table) : Cell :=
  let rows := orderRows call.order (t.filter (test call.filter))
  let unique := if call.distinct then
    distinctBy (fun a b => match call.fn.argument with
      | none => a == b
      | some e => e.eval a == e.eval b) rows
    else rows
  ((call.fn.eval unique).map Cell.num).getD .null

def Grouping.run (spec : Grouping) (t : Table) : Table :=
  let sets := spec.sets.getD [List.range spec.keys.length]
  sets.flatMap fun indices =>
    let key := fun r => (project spec.keys r).zipIdx.map fun (x,i) =>
      if indices.contains i then x else Cell.null
    let groups := if indices.isEmpty then [List.replicate spec.keys.length Cell.null]
                  else (t.map key).eraseDups
    groups.map fun k =>
      let group := t.filter fun r => key r == k
      k ++ spec.calls.map (fun a => a.run group)

end SummonDB
