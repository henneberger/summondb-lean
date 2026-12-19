import SummonDB.IR

namespace SummonDB

def Expr.plus (a b : Expr) : Expr :=
  if a = .lit 0 then b else if b = .lit 0 then a else
  match a, b with
  | .lit x, .lit y => .lit (x + y)
  | _, _ => .add a b

def Expr.times (a b : Expr) : Expr :=
  if a = .lit 0 ∨ b = .lit 0 then .lit 0 else
  if a = .lit 1 then b else if b = .lit 1 then a else
  match a, b with
  | .lit x, .lit y => .lit (x * y)
  | _, _ => .mul a b

@[simp] theorem Expr.plus_eval (r : Row) (a b : Expr) :
    (plus a b).eval r = a.eval r + b.eval r := by
  unfold plus
  split_ifs <;> first | (subst_vars; simp [eval]) | (split <;> rfl)

@[simp] theorem Expr.times_eval (r : Row) (a b : Expr) :
    (times a b).eval r = a.eval r * b.eval r := by
  unfold times
  split
  · next h => rcases h with h | h <;> simp [h, eval]
  · split_ifs <;> first | (subst_vars; simp [eval]) | (split <;> rfl)

def Expr.simplify : Expr → Expr
  | .add a b => plus a.simplify b.simplify
  | .mul a b => times a.simplify b.simplify
  | e => e

@[simp] theorem Expr.sound (r : Row) (e : Expr) : e.simplify.eval r = e.eval r := by
  induction e <;> simp_all [simplify, eval]

def Pred.reduce : Pred → Pred
  | .gt (.lit x) (.lit y) => .const (decide (x > y))
  | .eq (.lit x) (.lit y) => .const (decide (x = y))
  | .and (.const x) p | .and p (.const x) => if x then p else .const false
  | .or (.const x) p | .or p (.const x) => if x then .const true else p
  | .neg (.const x) => .const (!x)
  | .neg (.neg p) => p
  | p => p

@[simp] theorem Pred.reduce_eval (r : Row) (p : Pred) :
    p.reduce.eval r = p.eval r := by
  unfold reduce
  split <;> simp [eval, Expr.eval] <;> split <;> simp_all [eval]

def Pred.mapExpr (f : Expr → Expr) : Pred → Pred
  | .gt a b => .gt (f a) (f b)
  | .eq a b => .eq (f a) (f b)
  | .and a b => .and (a.mapExpr f) (b.mapExpr f)
  | .or a b => .or (a.mapExpr f) (b.mapExpr f)
  | .neg a => .neg (a.mapExpr f)
  | .const v => .const v

theorem Pred.map_eval (f : Expr → Expr) (r s : Row)
    (h : ∀ e, (f e).eval r = e.eval s) (p : Pred) :
    (p.mapExpr f).eval r = p.eval s := by
  induction p <;> simp_all [mapExpr, eval]

def Pred.fold : Pred → Pred
  | .and a b => reduce (.and a.fold b.fold)
  | .or a b => reduce (.or a.fold b.fold)
  | .neg a => reduce (.neg a.fold)
  | p => reduce p

@[simp] theorem Pred.fold_eval (r : Row) (p : Pred) : p.fold.eval r = p.eval r := by
  induction p <;> simp_all [fold, eval]

def Pred.simplify (p : Pred) := (p.mapExpr Expr.simplify).fold

@[simp] theorem Pred.sound (r : Row) (p : Pred) : p.simplify.eval r = p.eval r := by
  rw [simplify, fold_eval, map_eval _ r r (Expr.sound r)]

def Expr.substCols (es : List Expr) : Expr → Expr
  | .col i => es[i]?.getD (.lit 0)
  | .add a b => .add (a.substCols es) (b.substCols es)
  | .mul a b => .mul (a.substCols es) (b.substCols es)
  | .lit v => .lit v

theorem Expr.subst_eval (es : List Expr) (r : Row) (e : Expr) :
    (e.substCols es).eval r = e.eval (project es r) := by
  induction e with
  | col i =>
    simp only [substCols, eval, project, List.getElem?_map]
    cases es[i]? <;> rfl
  | _ => simp_all [substCols, eval]

end SummonDB
