import SummonDB.IR

namespace SummonDB

variable [cat : Catalog]

structure Stats where
  rows : String → Nat
  columns : Nat → ColumnStats := fun _ => {}
  /-- Estimated fraction kept, in basis points. -/
  selectivity : Pred → Nat := fun _ => 5000

def Stats.collect (db : DB) : Stats := { rows := fun n => (db n).length }

structure Weights where
  scan : Nat := 1
  scalar : Nat := 1
  emitRow : Nat := 1
  pair : Nat := 2

structure Estimate where
  rows : Nat
  cost : Nat
  deriving Repr

def FunctionEstimates.work (e : FunctionEstimates) (args : List ColumnStats) :=
  e.cpu args + e.memory args

def Expr.stats (s : Stats) : Expr → ColumnStats
  | .lit x => { distinct := some 1, lower := some x, upper := some x }
  | .col i => s.columns i
  | .call f a => f.get.estimates.output [a.stats s]
  | .call₂ f a b => f.get.estimates.output [a.stats s, b.stats s]
  | _ => {}

def Expr.workAt (s : Stats) : Expr → Nat
  | .call f a => f.get.estimates.work [a.stats s] + a.workAt s
  | .call₂ f a b => f.get.estimates.work [a.stats s,b.stats s] + a.workAt s + b.workAt s
  | .add a b | .mul a b => 1 + a.workAt s + b.workAt s
  | _ => 1

def Pred.workAt (s : Stats) : Pred → Nat
  | .call f a => f.get.estimates.work [a.stats s] + a.workAt s
  | .compare f a b => f.get.estimates.work [a.stats s,b.stats s] + a.workAt s + b.workAt s
  | .logic f a b => f.get.estimates.work [] + a.workAt s + b.workAt s
  | .boolean f a => f.get.estimates.work [] + a.workAt s
  | .const _ => 1
  | .gt a b | .eq a b => 1 + a.workAt s + b.workAt s
  | .and a b | .or a b => 1 + a.workAt s + b.workAt s
  | .neg a => 1 + a.workAt s

def Expr.work := Expr.workAt {rows := fun _ => 0}
def Pred.work := Pred.workAt {rows := fun _ => 0}

def Pred.hint (s : Stats) : Pred → Option Nat
  | .call f a => f.get.estimates.selectivity [a.stats s]
  | .compare f a b => f.get.estimates.selectivity [a.stats s,b.stats s]
  | .logic f _ _ => f.get.estimates.selectivity []
  | .boolean f _ => f.get.estimates.selectivity []
  | _ => none

def Stats.kept (s : Stats) (p : Pred) (n : Nat) : Nat :=
  match p with
  | .const true => n
  | .const false => 0
  | _ => min n (n * (p.hint s).getD (s.selectivity p) / 10000)

theorem Stats.kept_le (s : Stats) (p : Pred) (n : Nat) : s.kept p n ≤ n := by
  cases p with
  | const b => cases b <;> simp [kept]
  | _ => exact min_le_left _ _

end SummonDB
