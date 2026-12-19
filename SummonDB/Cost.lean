import SummonDB.IR

namespace SummonDB

structure Stats where
  rows : String → Nat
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

def Expr.work : Expr → Nat
  | .add a b | .mul a b => 1 + a.work + b.work
  | _ => 1

def Pred.work : Pred → Nat
  | .const _ => 1
  | .gt a b | .eq a b => 1 + a.work + b.work
  | .and a b | .or a b => 1 + a.work + b.work
  | .neg a => 1 + a.work

def Stats.kept (s : Stats) (p : Pred) (n : Nat) : Nat :=
  match p with
  | .const true => n
  | .const false => 0
  | _ => min n (n * s.selectivity p / 10000)

theorem Stats.kept_le (s : Stats) (p : Pred) (n : Nat) : s.kept p n ≤ n := by
  cases p with
  | const b => cases b <;> simp [kept]
  | _ => exact min_le_left _ _

def estimate (s : Stats) (w : Weights) : Plan → Estimate
  | .empty => ⟨0, 0⟩
  | .scan name => ⟨s.rows name, s.rows name * w.scan⟩
  | .filter p t =>
    let x := estimate s w t
    ⟨s.kept p x.rows, x.cost + x.rows * p.work * w.scalar⟩
  | .project es t =>
    let x := estimate s w t
    ⟨x.rows, x.cost + x.rows * (w.emitRow + (es.map Expr.work).sum * w.scalar)⟩
  | .unionAll l r =>
    let a := estimate s w l
    let b := estimate s w r
    ⟨a.rows + b.rows, a.cost + b.cost + (a.rows + b.rows) * w.emitRow⟩
  | .join p l r =>
    let a := estimate s w l
    let b := estimate s w r
    let pairs := a.rows * b.rows
    ⟨s.kept p pairs, a.cost + b.cost + pairs * (w.pair + p.work * w.scalar)⟩

abbrev Cost := Plan → Nat
def model (s : Stats) (w : Weights := {}) : Cost := fun t => (estimate s w t).cost

end SummonDB
