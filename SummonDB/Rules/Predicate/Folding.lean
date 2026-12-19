import SummonDB.Semantics.Values

namespace SummonDB

def Pred.literal : Truth → Pred
  | none => .unknown
  | some b => .const b

@[simp] theorem Pred.literal_eval (r : Row) (x : Truth) : (literal x).eval r = x := by
  cases x <;> rfl

def Pred.reduce : Pred → Pred
  | .gt (.lit x) (.lit y) => literal (x.sqlGt y)
  | .eq (.lit x) (.lit y) => literal (x.sqlEq y)
  | .isNull (.lit x) => .const (decide (x = .null))
  | .notDistinct (.lit x) (.lit y) => .const (decide (x = y))
  | .and (.const x) p | .and p (.const x) => if x then p else .const false
  | .or (.const x) p | .or p (.const x) => if x then .const true else p
  | .neg (.const x) => .const (!x)
  | .neg .unknown => .unknown
  | .neg (.neg p) => p
  | p => p

@[simp] theorem Pred.reduce_eval (r : Row) (p : Pred) :
    p.reduce.eval r = p.eval r := by
  have andLeft (x : Truth) (b : Bool) : Truth.and (some b) x = (if b then x else some false) := by
    cases b <;> rcases x with _ | (_ | _) <;> rfl
  have andRight (x : Truth) (b : Bool) : Truth.and x (some b) = (if b then x else some false) := by
    cases b <;> rcases x with _ | (_ | _) <;> rfl
  have orLeft (x : Truth) (b : Bool) : Truth.or (some b) x = (if b then some true else x) := by
    cases b <;> rcases x with _ | (_ | _) <;> rfl
  have orRight (x : Truth) (b : Bool) : Truth.or x (some b) = (if b then some true else x) := by
    cases b <;> rcases x with _ | (_ | _) <;> rfl
  have inv (x : Truth) : Truth.neg (Truth.neg x) = x := by rcases x with _ | (_ | _) <;> rfl
  unfold reduce
  split <;> simp [eval, Expr.eval, inv, andLeft, andRight, orLeft, orRight, apply_ite]
  all_goals first | rfl | split <;> simp_all

end SummonDB
