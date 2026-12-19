import SummonDB.Semantics.Values

namespace SummonDB

theorem Pred.gt_spec (r : Row) (a b : Expr) :
    (Pred.gt a b).eval r = some true ↔ (a.eval r).compare? (b.eval r) = some .gt := by
  simp [eval, Cell.sqlGt]

theorem Pred.eq_spec (r : Row) (a b : Expr) :
    (Pred.eq a b).eval r = some true ↔ a.eval r ≠ .null ∧ a.eval r = b.eval r := by
  simp [eval, Cell.sqlEq]
  intro e h; rw [← e]; exact h

theorem Pred.and_spec (r : Row) (a b : Pred) :
    (Pred.and a b).eval r = some true ↔ a.eval r = some true ∧ b.eval r = some true := by
  rw [eval]
  rcases a.eval r with _ | (_ | _) <;> rcases b.eval r with _ | (_ | _) <;> decide

theorem Pred.or_spec (r : Row) (a b : Pred) :
    (Pred.or a b).eval r = some true ↔ a.eval r = some true ∨ b.eval r = some true := by
  rw [eval]
  rcases a.eval r with _ | (_ | _) <;> rcases b.eval r with _ | (_ | _) <;> decide

theorem Pred.neg_spec (r : Row) (a : Pred) :
    (Pred.neg a).eval r = some true ↔ a.eval r = some false := by
  simp [eval, Truth.neg]

@[simp] theorem test_and (a b : Pred) (r : Row) :
    test (.and a b) r = (test a r && test b r) := by simp [test, Pred.eval]

end SummonDB
