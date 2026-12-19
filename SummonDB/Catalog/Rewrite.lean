import SummonDB.DAGSearch

namespace SummonDB
variable [cat : Catalog]

/-- A plugin can supply either kind of local rewrite, or both. -/
structure Rewrite where
  name : String
  expr : Expr → Expr := id
  expr_sound : ∀ r e, (expr e).eval r = e.eval r := by intros; rfl
  pred : Pred → Pred := id
  pred_sound : ∀ r p, (pred p).eval r = p.eval r := by intros; rfl

namespace Rewrite

def walk (w : Rewrite) : Expr → Expr
  | .call f x => w.expr (.call f (w.walk x))
  | .call₂ f x y => w.expr (.call₂ f (w.walk x) (w.walk y))
  | .add x y => w.expr (.add (w.walk x) (w.walk y))
  | .mul x y => w.expr (.mul (w.walk x) (w.walk y))
  | x => w.expr x

@[simp] theorem walk_sound (w : Rewrite) (r : Row) (e : Expr) :
    (w.walk e).eval r = e.eval r := by
  induction e <;> simp_all [walk, w.expr_sound, Expr.eval]

def visit (w : Rewrite) : Pred → Pred
  | .and a b => w.pred (.and (w.visit a) (w.visit b))
  | .or a b => w.pred (.or (w.visit a) (w.visit b))
  | .neg a => w.pred (.neg (w.visit a))
  | .logic f a b => w.pred (.logic f (w.visit a) (w.visit b))
  | .boolean f a => w.pred (.boolean f (w.visit a))
  | p => w.pred (p.mapExpr w.walk)

@[simp] theorem visit_sound (w : Rewrite) (r : Row) (p : Pred) :
    (w.visit p).eval r = p.eval r := by
  induction p <;> simp_all [visit, w.pred_sound, Pred.mapExpr, Pred.eval]

theorem test_eq (w : Rewrite) (p : Pred) : test (w.visit p) = test p :=
  funext fun r => w.visit_sound r p

theorem project_eq (w : Rewrite) (es : List Expr) : project (es.map w.walk) = project es := by
  funext r
  simp [project, List.map_map, Function.comp_def]

def localRule (w : Rewrite) : DAG.Local where
  apply _ n := match n with
    | .filter p i => .filter (w.visit p) i
    | .project es i => .project (es.map w.walk) i
    | .join p i j => .join (w.visit p) i j
    | .filterPair p q i => .filterPair (w.visit p) (w.visit q) i
    | .filterUnion p i j => .filterUnion (w.visit p) i j
    | .filterProject p es i => .filterProject (w.visit p) (es.map w.walk) i
    | n => n
  sound := by
    intro db g n
    cases n <;> simp [DAG.Node.exec, test_eq, project_eq]

/-- Group nested applications to expose constants and move literals to the right. -/
def reorder (f : Key cat.binary) (x y : Expr) : Expr :=
  match x with
  | .call₂ g a b =>
    if g = f ∧ f.get.associative.isSome then .call₂ f a (.call₂ f b y) else .call₂ f x y
  | .lit _ => if f.get.commutative.isSome then .call₂ f y x else .call₂ f x y
  | _ => .call₂ f x y

theorem reorder_sound (f : Key cat.binary) (x y : Expr) (r : Row) :
    (reorder f x y).eval r = f.get.eval (x.eval r,y.eval r) := by
  unfold reorder
  split
  · split
    · next h =>
      rcases h with ⟨rfl,h⟩
      obtain ⟨law,_⟩ := Option.isSome_iff_exists.mp h
      exact (law.down _ _ _).symm
    · rfl
  · split
    · next h =>
      obtain ⟨law,_⟩ := Option.isSome_iff_exists.mp h
      exact law.down _ _
    · rfl
  · rfl

def normalize : Expr → Expr
  | .call₂ f x y =>
    match f.get.absorbing with
    | none => reorder f x y
    | some e => if x = .lit e.val ∨ y = .lit e.val then .lit e.val else reorder f x y
  | e => e

theorem normalize_sound (r : Row) (e : Expr) : (normalize e).eval r = e.eval r := by
  unfold normalize
  split
  · split
    · exact reorder_sound _ _ _ _
    · next a _ =>
      split
      · next h =>
        rcases h with h | h
        · rw [h]; exact (a.property _).2.symm
        · rw [h]; exact (a.property _).1.symm
      · exact reorder_sound _ _ _ _
  · rfl

def cancel : Pred → Pred
  | .eq (.call f x) (.call g y) =>
    if f = g ∧ f.get.injective.isSome then .eq x y else .eq (.call f x) (.call g y)
  | .gt (.call f x) (.call g y) =>
    if f = g ∧ f.get.injective.isSome ∧ f.get.monotone.isSome then .gt x y
    else .gt (.call f x) (.call g y)
  | p => p

theorem cancel_sound (r : Row) (p : Pred) : (cancel p).eval r = p.eval r := by
  unfold cancel
  split
  · split
    · next h =>
      rcases h with ⟨rfl,h⟩
      obtain ⟨inj,_⟩ := Option.isSome_iff_exists.mp h
      simp [Pred.eval, Expr.eval, inj.down.eq_iff]
    · rfl
  · next f x g y =>
    split
    · next h =>
      rcases h with ⟨rfl,hi,hm⟩
      obtain ⟨inj,_⟩ := Option.isSome_iff_exists.mp hi
      obtain ⟨mono,_⟩ := Option.isSome_iff_exists.mp hm
      have iff (a b : Int) : f.get.eval a > f.get.eval b ↔ a > b := by
        constructor
        · intro h
          by_contra hn
          have := mono.down a b (by omega)
          omega
        · intro h
          have le := mono.down b a (by omega)
          have ne : f.get.eval b ≠ f.get.eval a := by
            intro he
            have := inj.down he
            omega
          omega
      simp [Pred.eval, Expr.eval, iff]
    · rfl
  · rfl

def algebra : Rewrite where
  name := "catalog laws"
  expr := normalize
  expr_sound := normalize_sound
  pred := cancel
  pred_sound := cancel_sound

end Rewrite

/-- Assemble after catalog composition so all rules use the final key space. -/
structure Optimizer where
  stats : Stats
  weights : Weights := {}
  rules : List Rewrite := []

def Optimizer.passes (o : Optimizer) := (o.rules ++ [Rewrite.algebra]).map Rewrite.localRule ++ DAG.schedule

def Optimizer.graph (o : Optimizer) (g : DAG.Graph) (width : Option Nat := none) :=
  DAG.optimize (DAG.cost o.stats o.weights) g o.passes width

theorem Optimizer.graph_sound (o : Optimizer) (g : DAG.Graph) (db : DB) (width : Option Nat) :
    DAG.eval db (o.graph g width) = DAG.eval db g :=
  DAG.optimize_sound _ _ _ _ db

end SummonDB
