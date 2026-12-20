import SummonDB.Rewrite.Local
import SummonDB.Semantics.Substitution

namespace SummonDB.DAG

structure Scalar where
  expr : Expr → Expr := id
  pred : Pred → Pred := id
  expr_sound : ∀ r e, (expr e).eval r = e.eval r := by intros; rfl
  pred_sound : ∀ r p, (pred p).eval r = p.eval r := by intros; rfl

  accept : Pred → Pred := id
  accept_sound : ∀ p r, test (accept p) r = test p r := by intros; rfl

namespace Scalar

def walk (f : Scalar) : Expr → Expr
  | .abs x => f.expr (.abs (f.walk x))
  | .add x y => f.expr (.add (f.walk x) (f.walk y))
  | .call builtin x y => f.expr (.call builtin (f.walk x) (f.walk y))
  | .mul x y => f.expr (.mul (f.walk x) (f.walk y))
  | e => f.expr e

theorem walk_sound (f : Scalar) (r : Row) (e : Expr) : (f.walk e).eval r = e.eval r := by
  induction e <;> simp_all [walk, f.expr_sound, Expr.eval]

def foldPred (f : Scalar) : Pred → Pred
  | .and p q => f.pred (.and (f.foldPred p) (f.foldPred q))
  | .or p q => f.pred (.or (f.foldPred p) (f.foldPred q))
  | .neg p => f.pred (.neg (f.foldPred p))
  | p => f.pred p

theorem fold_sound (f : Scalar) (r : Row) (p : Pred) : (f.foldPred p).eval r = p.eval r := by
  induction p <;> simp_all [foldPred, f.pred_sound, Pred.eval]

def visit (f : Scalar) (p : Pred) := f.foldPred (p.mapExpr f.walk)

theorem visit_sound (f : Scalar) (r : Row) (p : Pred) : (f.visit p).eval r = p.eval r := by
  rw [visit, fold_sound, Pred.map_eval _ r r (f.walk_sound r)]

theorem test_sound (f : Scalar) (p : Pred) : test (f.visit p) = test p :=
  funext fun r => congrArg Truth.accept (f.visit_sound r p)

def condition (f : Scalar) (p : Pred) := f.accept (f.visit p)

theorem condition_sound (f : Scalar) (p : Pred) : test (f.condition p) = test p := by
  unfold condition
  exact (funext (f.accept_sound _)).trans (f.test_sound p)

theorem project_sound (f : Scalar) (es : List Expr) : project (es.map f.walk) = project es := by
  funext r
  simp [project, List.map_map, Function.comp_def, f.walk_sound]

theorem join_sound (f : Scalar) (k : JoinKind) (p : Pred) (l r : Table) (limit : Option Nat) :
    joinRows k (f.condition p) l r limit = joinRows k p l r limit := by
  simp only [joinRows, f.condition_sound]

end Scalar
end SummonDB.DAG
