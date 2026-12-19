import SummonDB.Rules.Predicate.Folding
import SummonDB.Rules.Predicate.Implication
import SummonDB.Rewrite.Scalar
import SummonDB.Rewrite.Composition

namespace SummonDB

/-! ## Level 1: Exact 3-valued Truth-Preserving Predicate Normalization -/

private theorem truth_and_idem (x : Truth) : Truth.and x x = x := by
  rcases x with _ | (_ | _) <;> rfl

private theorem truth_or_idem (x : Truth) : Truth.or x x = x := by
  rcases x with _ | (_ | _) <;> rfl

private theorem truth_and_comm (x y : Truth) : Truth.and x y = Truth.and y x := by
  rcases x with _ | (_ | _) <;> rcases y with _ | (_ | _) <;> rfl

private theorem truth_or_comm (x y : Truth) : Truth.or x y = Truth.or y x := by
  rcases x with _ | (_ | _) <;> rcases y with _ | (_ | _) <;> rfl

private theorem truth_and_assoc (x y z : Truth) :
    Truth.and (Truth.and x y) z = Truth.and x (Truth.and y z) := by
  rcases x with _ | (_ | _) <;> rcases y with _ | (_ | _) <;> rcases z with _ | (_ | _) <;> rfl

private theorem truth_or_assoc (x y z : Truth) :
    Truth.or (Truth.or x y) z = Truth.or x (Truth.or y z) := by
  rcases x with _ | (_ | _) <;> rcases y with _ | (_ | _) <;> rcases z with _ | (_ | _) <;> rfl

private theorem truth_and_or_absorb (x y : Truth) :
    Truth.and x (Truth.or x y) = x := by
  rcases x with _ | (_ | _) <;> rcases y with _ | (_ | _) <;> rfl

private theorem truth_or_and_absorb (x y : Truth) :
    Truth.or x (Truth.and x y) = x := by
  rcases x with _ | (_ | _) <;> rcases y with _ | (_ | _) <;> rfl

private theorem truth_or_and_distrib (a b c : Truth) :
    Truth.or (Truth.and a b) (Truth.and a c) = Truth.and a (Truth.or b c) := by
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;> rcases c with _ | (_ | _) <;> rfl

private theorem truth_and_or_distrib (a b c : Truth) :
    Truth.and (Truth.or a b) (Truth.or a c) = Truth.or a (Truth.and b c) := by
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;> rcases c with _ | (_ | _) <;> rfl

private theorem truth_neg_and_neg (a b : Truth) :
    Truth.neg (Truth.and (Truth.neg a) (Truth.neg b)) = Truth.or a b := by
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;> rfl

private theorem truth_neg_or_neg (a b : Truth) :
    Truth.neg (Truth.or (Truth.neg a) (Truth.neg b)) = Truth.and a b := by
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;> rfl

private theorem truth_and_neg_bool (b : Bool) :
    Truth.and (some b) (Truth.neg (some b)) = some false := by
  cases b <;> rfl

private theorem truth_or_neg_bool (b : Bool) :
    Truth.or (some b) (Truth.neg (some b)) = some true := by
  cases b <;> rfl

private theorem truth_and_or_neg_bool (b : Bool) (y : Truth) :
    Truth.and (some b) (Truth.or (Truth.neg (some b)) y) = Truth.and (some b) y := by
  cases b <;> rcases y with _ | (_ | _) <;> rfl

private theorem truth_or_and_neg_bool (b : Bool) (y : Truth) :
    Truth.or (some b) (Truth.and (Truth.neg (some b)) y) = Truth.or (some b) y := by
  cases b <;> rcases y with _ | (_ | _) <;> rfl

/-- NULL-safe atomic predicate reductions that preserve exact 3-valued `Truth`. -/
def Pred.normalizeNullAtom : Pred → Pred
  | .notDistinct a b =>
      if a == b then .const true
      else match a, b with
        | x, .lit (.scalar .null) | .lit (.scalar .null), x => .isNull x
        | _, _ => .notDistinct a b
  | .eq _ (.lit (.scalar .null)) | .eq (.lit (.scalar .null)) _ => .unknown
  | .gt a (.lit v) => if !v.isOrderedScalar then .unknown else .gt a (.lit v)
  | .gt (.lit v) b => if !v.isOrderedScalar then .unknown else .gt (.lit v) b
  | .isNull (.abs x) => if x.isNumericOrNull then .isNull x else .isNull (.abs x)
  | .isNull (.add x (.lit (.scalar (.num c)))) =>
      if x.isNumericOrNull then .isNull x else .isNull (.add x (.lit (.num c)))
  | .isNull (.add (.lit (.scalar (.num c))) x) =>
      if x.isNumericOrNull then .isNull x else .isNull (.add (.lit (.num c)) x)
  | .isNull (.mul x (.lit (.scalar (.num c)))) =>
      if x.isNumericOrNull then .isNull x else .isNull (.mul x (.lit (.num c)))
  | .isNull (.mul (.lit (.scalar (.num c))) x) =>
      if x.isNumericOrNull then .isNull x else .isNull (.mul (.lit (.num c)) x)
  | p => p

theorem Pred.normalizeNullAtom_eval (r : Row) (p : Pred) :
    p.normalizeNullAtom.eval r = p.eval r := by
  unfold normalizeNullAtom
  split
  · next a b =>
    split
    · next hab =>
      have heq : a = b := eq_of_beq hab
      subst heq
      simp [eval]
    · split
      · next x => simp [eval, Expr.eval, Cell.null]
      · next x => simp [eval, Expr.eval, Cell.null, eq_comm]
      · rfl
  · simp [eval, Expr.eval, Cell.sqlEq, Cell.null]
  · simp [eval, Expr.eval, Cell.sqlEq, Cell.null]
  · next a v =>
    split
    · next hv =>
      simp only [Bool.not_eq_true'] at hv
      simp [eval, Expr.eval, Cell.sqlGt, Cell.compare?_none_right _ hv]
    · rfl
  · next v b =>
    split
    · next hv =>
      simp only [Bool.not_eq_true'] at hv
      simp [eval, Expr.eval, Cell.sqlGt, Cell.compare?_none_left hv]
    · rfl
  · next x =>
    split
    · next hx =>
      rcases Expr.isNumericOrNull_spec r x hx with hnull | ⟨q, hnum⟩
      · simp [eval, Expr.eval, hnull, Cell.absolute, Cell.null, Cell.number?]
      · simp only [eval, Expr.eval, hnum, Cell.absolute, Cell.num, Cell.number?, Cell.null]
        split <;> simp
    · rfl
  · next x c =>
    split
    · next hx =>
      rcases Expr.isNumericOrNull_spec r x hx with hnull | ⟨q, hnum⟩
      · simp [eval, Expr.eval, hnull, Cell.arith, Cell.null, Cell.number?]
      · simp [eval, Expr.eval, hnum, Cell.arith, Cell.num, Cell.number?, Cell.null]
    · rfl
  · next c x _ =>
    split
    · next hx =>
      rcases Expr.isNumericOrNull_spec r x hx with hnull | ⟨q, hnum⟩
      · simp [eval, Expr.eval, hnull, Cell.arith, Cell.null, Cell.number?]
      · simp [eval, Expr.eval, hnum, Cell.arith, Cell.num, Cell.number?, Cell.null]
    · rfl
  · next x c =>
    split
    · next hx =>
      rcases Expr.isNumericOrNull_spec r x hx with hnull | ⟨q, hnum⟩
      · simp [eval, Expr.eval, hnull, Cell.arith, Cell.null, Cell.number?]
      · simp [eval, Expr.eval, hnum, Cell.arith, Cell.num, Cell.number?, Cell.null]
    · rfl
  · next c x _ =>
    split
    · next hx =>
      rcases Expr.isNumericOrNull_spec r x hx with hnull | ⟨q, hnum⟩
      · simp [eval, Expr.eval, hnull, Cell.arith, Cell.null, Cell.number?]
      · simp [eval, Expr.eval, hnum, Cell.arith, Cell.num, Cell.number?, Cell.null]
    · rfl
  · rfl

/-- Exact 3-valued Kleene Boolean absorption, idempotence, factoring, and guarded
two-valued complement simplifications on `and`. -/
def Pred.normalizeAnd (p q : Pred) : Pred :=
  if p == q then p
  else if q == .neg p && p.isBoolean then .const false
  else if p == .neg q && q.isBoolean then .const false
  else match p, q with
    | a, .or b c =>
        if a == b || a == c then a
        else if a.isBoolean && b == .neg a then .and a c
        else if a.isBoolean && c == .neg a then .and a b
        else match a with
          | .or d e =>
              if d == b then .or d (.and e c)
              else if d == c then .or d (.and e b)
              else if e == b then .or e (.and d c)
              else if e == c then .or e (.and d b)
              else .and a (.or b c)
          | _ => .and a (.or b c)
    | .or b c, a =>
        if a == b || a == c then a
        else if a.isBoolean && b == .neg a then .and c a
        else if a.isBoolean && c == .neg a then .and b a
        else .and (.or b c) a
    | .and a b, c => if c == a || c == b then .and a b else .and (.and a b) c
    | a, .and b c => if a == b || a == c then .and b c else .and a (.and b c)
    | _, _ => .and p q

theorem Pred.normalizeAnd_eval (r : Row) (p q : Pred) :
    (Pred.normalizeAnd p q).eval r = (Pred.and p q).eval r := by
  unfold normalizeAnd
  by_cases h1 : (p == q) = true
  · rw [if_pos h1]
    have hpq : p = q := eq_of_beq h1
    subst hpq
    simp [eval, truth_and_idem]
  · rw [if_neg h1]
    by_cases h2 : (q == .neg p && p.isBoolean) = true
    · rw [if_pos h2]
      simp only [Bool.and_eq_true, beq_iff_eq] at h2
      rcases h2 with ⟨rfl, hb⟩
      obtain ⟨v, hv⟩ := Pred.isBoolean_spec r p hb
      simp [eval, hv, truth_and_neg_bool]
    · rw [if_neg h2]
      by_cases h3 : (p == .neg q && q.isBoolean) = true
      · rw [if_pos h3]
        simp only [Bool.and_eq_true, beq_iff_eq] at h3
        rcases h3 with ⟨rfl, hb⟩
        obtain ⟨v, hv⟩ := Pred.isBoolean_spec r q hb
        simp [eval, hv, truth_and_comm, truth_and_neg_bool]
      · rw [if_neg h3]
        split
        · next _ b c =>
          by_cases ha : (p == b || p == c) = true
          · rw [if_pos ha]
            simp only [Bool.or_eq_true, beq_iff_eq] at ha
            rcases ha with rfl | rfl
            · simp [eval, truth_and_or_absorb]
            · simp [eval, truth_or_comm (b.eval r), truth_and_or_absorb]
          · rw [if_neg ha]
            by_cases hb1 : (p.isBoolean && b == .neg p) = true
            · rw [if_pos hb1]
              simp only [Bool.and_eq_true, beq_iff_eq] at hb1
              rcases hb1 with ⟨hbool, rfl⟩
              obtain ⟨v, hv⟩ := Pred.isBoolean_spec r p hbool
              simp [eval, hv, truth_and_or_neg_bool]
            · rw [if_neg hb1]
              by_cases hc1 : (p.isBoolean && c == .neg p) = true
              · rw [if_pos hc1]
                simp only [Bool.and_eq_true, beq_iff_eq] at hc1
                rcases hc1 with ⟨hbool, rfl⟩
                obtain ⟨v, hv⟩ := Pred.isBoolean_spec r p hbool
                simp [eval, hv, truth_or_comm (b.eval r), truth_and_or_neg_bool]
              · rw [if_neg hc1]
                cases p with
                | or d e =>
                  dsimp
                  by_cases hdb : (d == b) = true
                  · rw [if_pos hdb]; have := eq_of_beq hdb; subst this
                    simp [eval, truth_and_or_distrib]
                  · rw [if_neg hdb]
                    by_cases hdc : (d == c) = true
                    · rw [if_pos hdc]; have := eq_of_beq hdc; subst this
                      simp [eval, truth_or_comm (b.eval r), truth_and_or_distrib]
                    · rw [if_neg hdc]
                      by_cases heb : (e == b) = true
                      · rw [if_pos heb]; have := eq_of_beq heb; subst this
                        simp [eval, truth_or_comm (d.eval r), truth_and_or_distrib]
                      · rw [if_neg heb]
                        by_cases hec : (e == c) = true
                        · rw [if_pos hec]; have := eq_of_beq hec; subst this
                          simp [eval, truth_or_comm (d.eval r), truth_or_comm (b.eval r),
                            truth_and_or_distrib]
                        · rw [if_neg hec]
                | _ => rfl
        · next _ b c _ =>
          by_cases ha : (q == b || q == c) = true
          · rw [if_pos ha]
            simp only [Bool.or_eq_true, beq_iff_eq] at ha
            rcases ha with rfl | rfl
            · simp [eval, truth_and_comm, truth_and_or_absorb]
            · simp [eval, truth_and_comm, truth_or_comm (b.eval r), truth_and_or_absorb]
          · rw [if_neg ha]
            by_cases hb1 : (q.isBoolean && b == .neg q) = true
            · rw [if_pos hb1]
              simp only [Bool.and_eq_true, beq_iff_eq] at hb1
              rcases hb1 with ⟨hbool, rfl⟩
              obtain ⟨v, hv⟩ := Pred.isBoolean_spec r q hbool
              simp [eval, hv, truth_and_comm, truth_and_or_neg_bool]
            · rw [if_neg hb1]
              by_cases hc1 : (q.isBoolean && c == .neg q) = true
              · rw [if_pos hc1]
                simp only [Bool.and_eq_true, beq_iff_eq] at hc1
                rcases hc1 with ⟨hbool, rfl⟩
                obtain ⟨v, hv⟩ := Pred.isBoolean_spec r q hbool
                simp [eval, hv, truth_and_comm, truth_or_comm (b.eval r), truth_and_or_neg_bool]
              · rw [if_neg hc1]
        · next _ a b _ =>
          split
          · next hc =>
            simp only [Bool.or_eq_true, beq_iff_eq] at hc
            rcases hc with rfl | rfl
            · simp only [eval]
              rw [truth_and_comm (Truth.and _ _), ← truth_and_assoc, truth_and_idem]
            · simp only [eval]
              rw [truth_and_assoc, truth_and_idem]
          · rfl
        · next _ b c _ _ =>
          split
          · next ha =>
            simp only [Bool.or_eq_true, beq_iff_eq] at ha
            rcases ha with rfl | rfl
            · simp only [eval]
              rw [← truth_and_assoc, truth_and_idem]
            · simp only [eval]
              rw [truth_and_comm (p.eval r), truth_and_assoc, truth_and_idem]
          · rfl
        · rfl

/-- Exact 3-valued Kleene Boolean absorption, idempotence, factoring, and guarded
two-valued complement simplifications on `or`. -/
def Pred.normalizeOr (p q : Pred) : Pred :=
  if p == q then p
  else if q == .neg p && p.isBoolean then .const true
  else if p == .neg q && q.isBoolean then .const true
  else match p, q with
    | a, .and b c =>
        if a == b || a == c then a
        else if a.isBoolean && b == .neg a then .or a c
        else if a.isBoolean && c == .neg a then .or a b
        else match a with
          | .and d e =>
              if d == b then .and d (.or e c)
              else if d == c then .and d (.or e b)
              else if e == b then .and e (.or d c)
              else if e == c then .and e (.or d b)
              else .or a (.and b c)
          | _ => .or a (.and b c)
    | .and b c, a =>
        if a == b || a == c then a
        else if a.isBoolean && b == .neg a then .or c a
        else if a.isBoolean && c == .neg a then .or b a
        else .or (.and b c) a
    | .or a b, c => if c == a || c == b then .or a b else .or (.or a b) c
    | a, .or b c => if a == b || a == c then .or b c else .or a (.or b c)
    | _, _ => .or p q

theorem Pred.normalizeOr_eval (r : Row) (p q : Pred) :
    (Pred.normalizeOr p q).eval r = (Pred.or p q).eval r := by
  unfold normalizeOr
  by_cases h1 : (p == q) = true
  · rw [if_pos h1]
    have hpq : p = q := eq_of_beq h1
    subst hpq
    simp [eval, truth_or_idem]
  · rw [if_neg h1]
    by_cases h2 : (q == .neg p && p.isBoolean) = true
    · rw [if_pos h2]
      simp only [Bool.and_eq_true, beq_iff_eq] at h2
      rcases h2 with ⟨rfl, hb⟩
      obtain ⟨v, hv⟩ := Pred.isBoolean_spec r p hb
      simp [eval, hv, truth_or_neg_bool]
    · rw [if_neg h2]
      by_cases h3 : (p == .neg q && q.isBoolean) = true
      · rw [if_pos h3]
        simp only [Bool.and_eq_true, beq_iff_eq] at h3
        rcases h3 with ⟨rfl, hb⟩
        obtain ⟨v, hv⟩ := Pred.isBoolean_spec r q hb
        simp [eval, hv, truth_or_comm, truth_or_neg_bool]
      · rw [if_neg h3]
        split
        · next _ b c =>
          by_cases ha : (p == b || p == c) = true
          · rw [if_pos ha]
            simp only [Bool.or_eq_true, beq_iff_eq] at ha
            rcases ha with rfl | rfl
            · simp [eval, truth_or_and_absorb]
            · simp [eval, truth_and_comm (b.eval r), truth_or_and_absorb]
          · rw [if_neg ha]
            by_cases hb1 : (p.isBoolean && b == .neg p) = true
            · rw [if_pos hb1]
              simp only [Bool.and_eq_true, beq_iff_eq] at hb1
              rcases hb1 with ⟨hbool, rfl⟩
              obtain ⟨v, hv⟩ := Pred.isBoolean_spec r p hbool
              simp [eval, hv, truth_or_and_neg_bool]
            · rw [if_neg hb1]
              by_cases hc1 : (p.isBoolean && c == .neg p) = true
              · rw [if_pos hc1]
                simp only [Bool.and_eq_true, beq_iff_eq] at hc1
                rcases hc1 with ⟨hbool, rfl⟩
                obtain ⟨v, hv⟩ := Pred.isBoolean_spec r p hbool
                simp [eval, hv, truth_and_comm (b.eval r), truth_or_and_neg_bool]
              · rw [if_neg hc1]
                cases p with
                | and d e =>
                  dsimp
                  by_cases hdb : (d == b) = true
                  · rw [if_pos hdb]; have := eq_of_beq hdb; subst this
                    simp [eval, truth_or_and_distrib]
                  · rw [if_neg hdb]
                    by_cases hdc : (d == c) = true
                    · rw [if_pos hdc]; have := eq_of_beq hdc; subst this
                      simp [eval, truth_and_comm (b.eval r), truth_or_and_distrib]
                    · rw [if_neg hdc]
                      by_cases heb : (e == b) = true
                      · rw [if_pos heb]; have := eq_of_beq heb; subst this
                        simp [eval, truth_and_comm (d.eval r), truth_or_and_distrib]
                      · rw [if_neg heb]
                        by_cases hec : (e == c) = true
                        · rw [if_pos hec]; have := eq_of_beq hec; subst this
                          simp [eval, truth_and_comm (d.eval r), truth_and_comm (b.eval r),
                            truth_or_and_distrib]
                        · rw [if_neg hec]
                | _ => rfl
        · next _ b c _ =>
          by_cases ha : (q == b || q == c) = true
          · rw [if_pos ha]
            simp only [Bool.or_eq_true, beq_iff_eq] at ha
            rcases ha with rfl | rfl
            · simp [eval, truth_or_comm, truth_or_and_absorb]
            · simp [eval, truth_or_comm, truth_and_comm (b.eval r), truth_or_and_absorb]
          · rw [if_neg ha]
            by_cases hb1 : (q.isBoolean && b == .neg q) = true
            · rw [if_pos hb1]
              simp only [Bool.and_eq_true, beq_iff_eq] at hb1
              rcases hb1 with ⟨hbool, rfl⟩
              obtain ⟨v, hv⟩ := Pred.isBoolean_spec r q hbool
              simp [eval, hv, truth_or_comm, truth_or_and_neg_bool]
            · rw [if_neg hb1]
              by_cases hc1 : (q.isBoolean && c == .neg q) = true
              · rw [if_pos hc1]
                simp only [Bool.and_eq_true, beq_iff_eq] at hc1
                rcases hc1 with ⟨hbool, rfl⟩
                obtain ⟨v, hv⟩ := Pred.isBoolean_spec r q hbool
                simp [eval, hv, truth_or_comm, truth_and_comm (b.eval r), truth_or_and_neg_bool]
              · rw [if_neg hc1]
        · next _ a b _ =>
          split
          · next hc =>
            simp only [Bool.or_eq_true, beq_iff_eq] at hc
            rcases hc with rfl | rfl
            · simp only [eval]
              rw [truth_or_comm (Truth.or _ _), ← truth_or_assoc, truth_or_idem]
            · simp only [eval]
              rw [truth_or_assoc, truth_or_idem]
          · rfl
        · next _ b c _ _ =>
          split
          · next ha =>
            simp only [Bool.or_eq_true, beq_iff_eq] at ha
            rcases ha with rfl | rfl
            · simp only [eval]
              rw [← truth_or_assoc, truth_or_idem]
            · simp only [eval]
              rw [truth_or_comm (p.eval r), truth_or_assoc, truth_or_idem]
          · rfl
        · rfl

/-- Exact 3-valued Boolean normalization step (dispatches `and`, `or`, and double-negation De Morgan). -/
def Pred.normalizeBool : Pred → Pred
  | .and p q => Pred.normalizeAnd p q
  | .or p q => Pred.normalizeOr p q
  | .neg (.and (.neg a) (.neg b)) => Pred.normalizeOr a b
  | .neg (.or (.neg a) (.neg b)) => Pred.normalizeAnd a b
  | p => p

theorem Pred.normalizeBool_eval (r : Row) (p : Pred) :
    p.normalizeBool.eval r = p.eval r := by
  unfold normalizeBool
  split
  · exact normalizeAnd_eval r _ _
  · exact normalizeOr_eval r _ _
  · next a b =>
    rw [normalizeOr_eval]
    simp [eval, truth_neg_and_neg]
  · next a b =>
    rw [normalizeAnd_eval]
    simp [eval, truth_neg_or_neg]
  · rfl

/-- Combined single-step 3-valued predicate reduction reusing `Pred.reduce` without duplicating it. -/
def Pred.reduceExtended (p : Pred) : Pred :=
  (p.reduce.normalizeNullAtom.normalizeBool).reduce

theorem Pred.reduceExtended_eval (r : Row) (p : Pred) :
    p.reduceExtended.eval r = p.eval r := by
  simp [reduceExtended, Pred.reduce_eval, Pred.normalizeNullAtom_eval, Pred.normalizeBool_eval]

/-- Combined 3-valued scalar reduction for expressions and predicates via `DAG.Scalar`. -/
def DAG.scalarReduction : DAG.Scalar where
  expr := Expr.reduceExtended
  pred := Pred.reduceExtended
  expr_sound := Expr.reduceExtended_eval
  pred_sound := Pred.reduceExtended_eval

end SummonDB
