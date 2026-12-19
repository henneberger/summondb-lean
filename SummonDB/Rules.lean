import SummonDB.Simplify

namespace SummonDB

def Rule.visit (r : Rule) : Plan → Plan
  | .filter p t => r.apply (.filter p (r.visit t))
  | .project es t => r.apply (.project es (r.visit t))
  | .unionAll a b => r.apply (.unionAll (r.visit a) (r.visit b))
  | .join p a b => r.apply (.join p (r.visit a) (r.visit b))
  | t => r.apply t

def Rule.bottomUp (r : Rule) : Rule where
  apply := r.visit
  sound := by
    intro t db
    induction t <;> rw [visit, r.sound _ db] <;> simp_all [Plan.eval]

def push : Plan → Plan
  | .filter p (.project es t) =>
    .project es (.filter (p.mapExpr (Expr.substCols es)) t)
  | .filter p (.unionAll a b) => .unionAll (.filter p a) (.filter p b)
  | t => t

def pushDown : Rule where
  apply := push
  sound := by
    intro t db
    unfold push
    split
    · next p es t =>
        have h : test (p.mapExpr (Expr.substCols es)) = test p ∘ project es := by
          funext r
          exact Pred.map_eval _ _ _ (Expr.subst_eval es r) p
        simp only [Plan.eval, List.filter_map, h]
    · simp [Plan.eval, List.filter_append]
    · rfl

def fuse : Plan → Plan
  | .filter p (.filter q t) => .filter (.and p q) t
  | .filter p (.join q l r) => .join (.and p q) l r
  | t => t

def fuseFilters : Rule where
  apply := fuse
  sound := by
    intro t db
    have hand (p q : Pred) : test (.and p q) = fun r => test p r && test q r := rfl
    unfold fuse
    split <;> simp [Plan.eval, List.filter_filter, hand]

def swap : Plan → Plan
  | .filter p (.filter q t) => .filter q (.filter p t)
  | t => t

def swapFilters : Rule where
  apply := swap
  sound := by
    intro t db
    unfold swap
    split <;> simp [Plan.eval, List.filter_filter, Bool.and_comm]

def simplifyNode : Plan → Plan
  | .filter p t => .filter p.simplify t
  | .join p l r => .join p.simplify l r
  | .project es t => .project (es.map Expr.simplify) t
  | t => t

def simplifyExpressions : Rule where
  apply := simplifyNode
  sound := by
    intro t db
    have hp (p : Pred) : test p.simplify = test p := funext fun r => Pred.sound r p
    have he (es : List Expr) : project (es.map Expr.simplify) = project es := by
      funext r
      simp [project, List.map_map, Function.comp_def]
    cases t <;> simp [simplifyNode, Plan.eval, hp, he]

def prune : Plan → Plan
  | .filter (.const true) t => t
  | .filter (.const false) _ => .empty
  | .unionAll .empty t | .unionAll t .empty => t
  | .project _ .empty | .filter _ .empty => .empty
  | t => t

def pruneTrivial : Rule where
  apply := prune
  sound := by
    intro t db
    have ht : test (.const true) = fun _ => true := rfl
    unfold prune
    split <;> simp [Plan.eval, ht, test, Pred.eval]
    symm
    apply List.filter_eq_self.mpr
    simp

abbrev Program := List Rule

def schedule : Program :=
  [simplifyExpressions, pruneTrivial, swapFilters, pushDown, pushDown,
   fuseFilters, simplifyExpressions, pruneTrivial].map Rule.bottomUp

def run : Program → Plan → Plan
  | [], t => t
  | r :: rs, t => run rs (r.apply t)

theorem run_sound (rs : Program) (t : Plan) : Equivalent (run rs t) t := by
  induction rs generalizing t with
  | nil => exact fun _ => rfl
  | cons r rs ih => exact fun db => (ih _ db).trans (r.sound t db)

def hep (rs : Program) (t : Plan) : Nat → Plan
  | 0 => t
  | n+1 => run rs (hep rs t n)

theorem hep_sound (rs : Program) (t : Plan) (n : Nat) : Equivalent (hep rs t n) t := by
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih => exact fun db => (run_sound rs _ db).trans (ih db)

end SummonDB
