import SummonDB.IR

namespace SummonDB

variable [cat : Catalog]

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

def Expr.unaryCall (f : Key cat.unary) (x : Expr) : Expr :=
  match x with
  | .lit a => .lit (f.get.eval a)
  | .call g _ => if f = g ∧ f.get.idempotent.isSome then x else .call f x
  | _ => .call f x

@[simp] theorem Expr.unaryCall_eval (f : Key cat.unary) (x : Expr) (r : Row) :
    (unaryCall f x).eval r = f.get.eval (x.eval r) := by
  unfold unaryCall
  split
  · rfl
  · split
    · next h =>
        rcases h with ⟨rfl, h⟩
        obtain ⟨law, _⟩ := Option.isSome_iff_exists.mp h
        exact (law.down _).symm
    · rfl
  · rfl

def Expr.binaryCall (f : Key cat.binary) (a b : Expr) : Expr :=
  match a, b with
  | .lit x, .lit y => .lit (f.get.eval (x,y))
  | _, _ =>
    match f.get.identity with
    | some e => if a = .lit e.val then b else if b = .lit e.val then a else .call₂ f a b
    | none => .call₂ f a b

@[simp] theorem Expr.binaryCall_eval (f : Key cat.binary) (a b : Expr) (r : Row) :
    (binaryCall f a b).eval r = f.get.eval (a.eval r,b.eval r) := by
  unfold binaryCall
  split
  · rfl
  · split
    · next e _ =>
      split
      · next h => rw [h]; exact (e.property _).2.symm
      · split
        · next h => rw [h]; exact (e.property _).1.symm
        · rfl
    · rfl

def Expr.simplify : Expr → Expr
  | .call f x => unaryCall f x.simplify
  | .call₂ f x y => binaryCall f x.simplify y.simplify
  | .add a b => plus a.simplify b.simplify
  | .mul a b => times a.simplify b.simplify
  | e => e

@[simp] theorem Expr.sound (r : Row) (e : Expr) : e.simplify.eval r = e.eval r := by
  induction e <;> simp_all [simplify, eval]

def Pred.reduce : Pred → Pred
  | .call f (.lit x) => .const (f.get.eval x)
  | .compare f (.lit x) (.lit y) => .const (f.get.eval (x,y))
  | .logic f (.const x) (.const y) => .const (f.get.eval (x,y))
  | .boolean f (.const x) => .const (f.get.eval x)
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
  | .call g x => .call g (f x)
  | .compare g x y => .compare g (f x) (f y)
  | .logic g x y => .logic g (x.mapExpr f) (y.mapExpr f)
  | .boolean g x => .boolean g (x.mapExpr f)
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
  | .logic f x y => reduce (.logic f x.fold y.fold)
  | .boolean f x => reduce (.boolean f x.fold)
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
  | .call f x => .call f (x.substCols es)
  | .call₂ f x y => .call₂ f (x.substCols es) (y.substCols es)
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
