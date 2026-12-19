import SummonDB.Catalog.Types

namespace SummonDB

variable [cat : Catalog]

inductive Expr where
  | call (f : Key cat.unary) (x : Expr)
  | call₂ (f : Key cat.binary) (x y : Expr)
  | lit (v : Int)
  | col (i : Nat)
  | add (a b : Expr)
  | mul (a b : Expr)
  deriving Repr, DecidableEq, Hashable

def Expr.eval (r : Row) : Expr → Int
  | .call f x => f.get.eval (x.eval r)
  | .call₂ f x y => f.get.eval (x.eval r, y.eval r)
  | .lit v => v
  | .col i => r[i]?.getD 0
  | .add a b => a.eval r + b.eval r
  | .mul a b => a.eval r * b.eval r

inductive Pred where
  | call (f : Key cat.predicates) (x : Expr)
  | compare (f : Key cat.comparisons) (x y : Expr)
  | logic (f : Key cat.logic) (x y : Pred)
  | boolean (f : Key cat.boolean) (x : Pred)
  | const (v : Bool)
  | gt (a b : Expr)
  | eq (a b : Expr)
  | and (a b : Pred)
  | or (a b : Pred)
  | neg (p : Pred)
  deriving Repr, DecidableEq, Hashable

def Pred.eval (r : Row) : Pred → Bool
  | .call f x => f.get.eval (x.eval r)
  | .compare f x y => f.get.eval (x.eval r, y.eval r)
  | .logic f x y => f.get.eval (x.eval r, y.eval r)
  | .boolean f x => f.get.eval (x.eval r)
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

end SummonDB
