import Mathlib.Data.Rat.Defs

namespace SummonDB

abbrev Row := List Int
abbrev Table := List Row
abbrev DB := String → Table

inductive Expr where
  | lit (v : Int)
  | col (i : Nat)
  | add (a b : Expr)
  | mul (a b : Expr)
  deriving Repr, DecidableEq, Hashable

def Expr.eval (r : Row) : Expr → Int
  | .lit v => v
  | .col i => r[i]?.getD 0
  | .add a b => a.eval r + b.eval r
  | .mul a b => a.eval r * b.eval r

inductive Pred where
  | const (v : Bool)
  | gt (a b : Expr)
  | eq (a b : Expr)
  | and (a b : Pred)
  | or (a b : Pred)
  | neg (p : Pred)
  deriving Repr, DecidableEq, Hashable

def Pred.eval (r : Row) : Pred → Bool
  | .const b => b
  | .gt a b => decide (a.eval r > b.eval r)
  | .eq a b => decide (a.eval r = b.eval r)
  | .and a b => a.eval r && b.eval r
  | .or a b => a.eval r || b.eval r
  | .neg p => !(p.eval r)

theorem Pred.gt_spec (r : Row) (a b : Expr) :
    (Pred.gt a b).eval r = true ↔ a.eval r > b.eval r := by simp [eval]

theorem Pred.eq_spec (r : Row) (a b : Expr) :
    (Pred.eq a b).eval r = true ↔ a.eval r = b.eval r := by simp [eval]

theorem Pred.and_spec (r : Row) (a b : Pred) :
    (Pred.and a b).eval r = true ↔ a.eval r = true ∧ b.eval r = true := by simp [eval]

theorem Pred.or_spec (r : Row) (a b : Pred) :
    (Pred.or a b).eval r = true ↔ a.eval r = true ∨ b.eval r = true := by simp [eval]

theorem Pred.neg_spec (r : Row) (a : Pred) :
    (Pred.neg a).eval r = true ↔ ¬ a.eval r = true := by simp [eval]

def project (es : List Expr) (r : Row) := es.map (Expr.eval r)
def test (p : Pred) (r : Row) := p.eval r

inductive Plan where
  | scan (name : String)
  | empty
  | filter (p : Pred) (input : Plan)
  | project (es : List Expr) (input : Plan)
  | unionAll (l r : Plan)
  | join (onPred : Pred) (l r : Plan)
  deriving Repr, DecidableEq, Hashable

def Plan.eval (db : DB) : Plan → Table
  | .scan name => db name
  | .empty => []
  | .filter p t => (t.eval db).filter (test p)
  | .project es t => (t.eval db).map (SummonDB.project es)
  | .unionAll l r => l.eval db ++ r.eval db
  | .join p l r =>
    ((l.eval db).flatMap fun a => (r.eval db).map (a ++ ·)).filter (test p)

def Equivalent (a b : Plan) := ∀ db, a.eval db = b.eval db

structure Rule where
  apply : Plan → Plan
  sound : ∀ t, Equivalent (apply t) t

end SummonDB
