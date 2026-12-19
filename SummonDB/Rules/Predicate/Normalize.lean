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

/-! ## Level 2: Filter-Context (`Truth.accept`) Normalization, Propagation & Contradiction Collapse -/

/-- Substitute every occurrence of column `i` with `rep` inside an expression. -/
def Expr.substCol (i : Nat) (rep : Expr) : Expr → Expr
  | .col j => if j == i then rep else .col j
  | .lit v => .lit v
  | .abs a => .abs (Expr.substCol i rep a)
  | .add a b => .add (Expr.substCol i rep a) (Expr.substCol i rep b)
  | .mul a b => .mul (Expr.substCol i rep a) (Expr.substCol i rep b)

theorem Expr.substCol_eval (i : Nat) (rep : Expr) (r : Row)
    (h : rep.eval r = Row.atCol r i) (e : Expr) :
    (Expr.substCol i rep e).eval r = e.eval r := by
  induction e with
  | col j =>
    dsimp only [substCol]
    split
    · next hj =>
      have heq : j = i := eq_of_beq hj
      subst heq
      exact h
    · rfl
  | lit _ => rfl
  | abs a ih => simp [substCol, eval, ih]
  | add a b iha ihb => simp [substCol, eval, iha, ihb]
  | mul a b iha ihb => simp [substCol, eval, iha, ihb]

/-- Extract a sound column substitution `(i, rep)` guaranteed whenever `test c r = true`. -/
def Pred.colReplacement? : Pred → Option (Nat × Expr)
  | .eq (.col i) (.lit v) => if v == .null then none else some (i, .lit v)
  | .eq (.lit v) (.col i) => if v == .null then none else some (i, .lit v)
  | .notDistinct (.col i) (.lit v) => some (i, .lit v)
  | .notDistinct (.lit v) (.col i) => some (i, .lit v)
  | .isNull (.col i) => some (i, .lit .null)
  | .eq (.col i) (.col j) =>
      if i < j then some (j, .col i)
      else if j < i then some (i, .col j)
      else none
  | .notDistinct (.col i) (.col j) =>
      if i < j then some (j, .col i)
      else if j < i then some (i, .col j)
      else none
  | _ => none

theorem Pred.colReplacement?_sound (c : Pred) (i : Nat) (rep : Expr) (r : Row)
    (h : c.colReplacement? = some (i, rep)) (ht : test c r = true) :
    rep.eval r = Row.atCol r i := by
  have ht' : c.eval r = some true := by
    unfold test Truth.accept at ht
    cases hc : c.eval r with
    | none => simp [hc] at ht
    | some b => cases b <;> simp [hc] at ht ⊢
  cases c with
  | eq a b =>
    have heq := ((Pred.eq_spec r a b).mp ht').2
    cases a <;> cases b <;> simp only [colReplacement?] at h <;> try contradiction
    · split at h
      · contradiction
      · cases h; exact heq
    · split at h
      · contradiction
      · cases h; exact heq.symm
    · split at h
      · cases h; exact heq
      · split at h
        · cases h; exact heq.symm
        · contradiction
  | notDistinct a b =>
    have heq : a.eval r = b.eval r := by simpa [eval] using ht'
    cases a <;> cases b <;> simp only [colReplacement?] at h <;> try contradiction
    · cases h; exact heq
    · cases h; exact heq.symm
    · split at h
      · cases h; exact heq
      · split at h
        · cases h; exact heq.symm
        · contradiction
  | isNull a =>
    have heq : a.eval r = .null := by simpa [eval] using ht'
    cases a <;> simp only [colReplacement?] at h <;> try contradiction
    cases h; exact heq.symm
  | _ => simp [colReplacement?] at h

/-- Propagate constant, NULL, and column-equivalence bindings across all sibling conjuncts
without substituting a binding into itself. -/
def Pred.propagateAround : List Pred → List Pred → List Pred
  | pref, [] => pref.reverse
  | pref, c :: suff =>
    match c.colReplacement? with
    | some (i, rep) =>
      let sub := fun q : Pred => DAG.scalarReduction.visit (q.mapExpr (Expr.substCol i rep))
      propagateAround (c :: pref.map sub) (suff.map sub)
    | none => propagateAround (c :: pref) suff
termination_by _ suff => suff.length

theorem Pred.propagateAround_test (pref suff : List Pred) (r : Row) :
    (Pred.propagateAround pref suff).all (fun q => test q r) =
      (pref.all (fun q => test q r) && suff.all (fun q => test q r)) := by
  induction hn : suff.length generalizing pref suff with
  | zero =>
    have hnil : suff = [] := List.eq_nil_of_length_eq_zero hn
    subst hnil
    simp [propagateAround, List.all_reverse]
  | succ k ih =>
    cases suff with
    | nil => simp at hn
    | cons c suff' =>
      have hlen : suff'.length = k := Nat.succ.inj hn
      rw [propagateAround]
      cases hrep : c.colReplacement? with
      | none =>
        rw [ih (c :: pref) suff' hlen]
        simp only [List.all_cons]
        cases test c r <;> cases pref.all (fun q => test q r) <;> rfl
      | some pair =>
        rcases pair with ⟨i, rep⟩
        rw [ih _ _ (by simp [hlen])]
        simp only [List.all_cons]
        cases htc : test c r with
        | false =>
          simp
        | true =>
          have heq := Pred.colReplacement?_sound c i rep r hrep htc
          have hsub : ∀ q : Pred,
              test (DAG.scalarReduction.visit (q.mapExpr (Expr.substCol i rep))) r = test q r := by
            intro q
            rw [DAG.scalarReduction.test_sound]
            unfold test
            rw [Pred.map_eval _ r r (Expr.substCol_eval i rep r heq)]
          have hmap : ∀ xs : List Pred,
              (xs.map fun q => DAG.scalarReduction.visit (q.mapExpr (Expr.substCol i rep))).all
                (fun q => test q r) = xs.all (fun q => test q r) := by
            intro xs
            induction xs with
            | nil => rfl
            | cons x xs ihx => simp [hsub, ihx]
          simp [hmap]

/-- Rewrite self-equality `a = a` to `¬ isNull a` in filter (`Truth.accept`) context. -/
def Pred.selfEqToNotNull : Pred → Pred
  | .eq a b => if a == b then .neg (.isNull a) else .eq a b
  | p => p

theorem Pred.selfEqToNotNull_test (p : Pred) (r : Row) :
    test p.selfEqToNotNull r = test p r := by
  cases p with
  | eq a b =>
    dsimp only [selfEqToNotNull]
    split
    · next hab =>
      have heq : a = b := eq_of_beq hab
      subst heq
      by_cases hnull : a.eval r = .null <;>
        simp [test, eval, Cell.sqlEq, Truth.neg, Truth.accept, hnull]
    · rfl
  | _ => rfl

/-- Remove conjuncts that are `.const true` or implied by any sibling conjunct. -/
def Pred.dropRedundant : List Pred → List Pred → List Pred
  | kept, [] => kept.reverse
  | kept, c :: rest =>
    if c == .const true || kept.any (·.conjunctImplies c) || rest.any (·.conjunctImplies c) then
      dropRedundant kept rest
    else
      dropRedundant (c :: kept) rest

theorem Pred.dropRedundant_test (kept rest : List Pred) (r : Row) :
    (Pred.dropRedundant kept rest).all (fun q => test q r) =
      (kept.all (fun q => test q r) && rest.all (fun q => test q r)) := by
  induction rest generalizing kept with
  | nil =>
    simp [dropRedundant, List.all_reverse]
  | cons c rest ih =>
    unfold dropRedundant
    split
    · next hdrop =>
      rw [ih]
      simp only [List.all_cons]
      cases hk : kept.all (fun q => test q r) with
      | false => simp
      | true =>
        cases hr : rest.all (fun q => test q r) with
        | false => simp
        | true =>
          have htc : test c r = true := by
            simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at hdrop
            rcases hdrop with (rfl | ⟨k, hkm, hki⟩) | ⟨q, hqm, hqi⟩
            · rfl
            · exact Pred.conjunctImplies_sound k c r hki (List.all_eq_true.mp hk k hkm)
            · exact Pred.conjunctImplies_sound q c r hqi (List.all_eq_true.mp hr q hqm)
          simp [htc]
    · rw [ih]
      simp only [List.all_cons]
      cases test c r <;> cases kept.all (fun q => test q r) <;> rfl

private theorem all_flatMap_conjuncts (cs : List Pred) (r : Row) :
    (cs.flatMap Pred.conjuncts).all (fun q => test q r) = cs.all (fun q => test q r) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp [List.flatMap_cons, List.all_append, Pred.test_conjuncts, ih]

/-- Top-level filter-context normalizer: combines 3-valued scalar normalization,
bounded constant/NULL/equality propagation, contradiction collapse, self-equality
reduction, and implied conjunct removal. Preserves `test p` for every `Row`. -/
def Pred.normalizeFilter (p : Pred) : Pred :=
  let p1 := DAG.scalarReduction.visit p
  if p1.isContradiction then .const false
  else
    let cs1 := Pred.propagateAround [] p1.conjuncts
    let cs2 := (Pred.propagateAround [] (cs1.flatMap Pred.conjuncts)).flatMap Pred.conjuncts
    let p2 := Pred.ofConjuncts cs2
    if p2.isContradiction then .const false
    else
      let cs3 := cs2.map Pred.selfEqToNotNull
      let cs4 := Pred.dropRedundant [] cs3
      let p3 := DAG.scalarReduction.visit (Pred.ofConjuncts cs4)
      if p3.isContradiction then .const false else p3

theorem Pred.normalizeFilter_test (p : Pred) (r : Row) :
    test p.normalizeFilter r = test p r := by
  dsimp only [normalizeFilter]
  have hp1 : test (DAG.scalarReduction.visit p) r = test p r := by
    rw [DAG.scalarReduction.test_sound]
  split
  · next hc =>
    rw [← hp1, Pred.isContradiction_sound _ r hc]
    rfl
  · have hcs1 : (Pred.propagateAround [] (DAG.scalarReduction.visit p).conjuncts).all
        (fun q => test q r) = test p r := by
      rw [Pred.propagateAround_test, List.all_nil, Bool.true_and, Pred.test_conjuncts, hp1]
    have hcs2 : ((Pred.propagateAround []
        ((Pred.propagateAround [] (DAG.scalarReduction.visit p).conjuncts).flatMap Pred.conjuncts)).flatMap
        Pred.conjuncts).all (fun q => test q r) = test p r := by
      rw [all_flatMap_conjuncts, Pred.propagateAround_test, List.all_nil, Bool.true_and,
          all_flatMap_conjuncts, hcs1]
    have hp2 : test (Pred.ofConjuncts ((Pred.propagateAround []
        ((Pred.propagateAround [] (DAG.scalarReduction.visit p).conjuncts).flatMap Pred.conjuncts)).flatMap
        Pred.conjuncts)) r = test p r := by
      rw [Pred.test_ofConjuncts, hcs2]
    split
    · next hc2 =>
      rw [← hp2, Pred.isContradiction_sound _ r hc2]
      rfl
    · have hcs3 : (((Pred.propagateAround []
          ((Pred.propagateAround [] (DAG.scalarReduction.visit p).conjuncts).flatMap Pred.conjuncts)).flatMap
          Pred.conjuncts).map Pred.selfEqToNotNull).all (fun q => test q r) = test p r := by
        rw [← hcs2]
        generalize ((Pred.propagateAround []
          ((Pred.propagateAround [] (DAG.scalarReduction.visit p).conjuncts).flatMap Pred.conjuncts)).flatMap
          Pred.conjuncts) = xs
        induction xs with
        | nil => rfl
        | cons x xs ih => simp [Pred.selfEqToNotNull_test, ih]
      have hp3 : test (DAG.scalarReduction.visit (Pred.ofConjuncts (Pred.dropRedundant []
          (((Pred.propagateAround []
            ((Pred.propagateAround [] (DAG.scalarReduction.visit p).conjuncts).flatMap Pred.conjuncts)).flatMap
            Pred.conjuncts).map Pred.selfEqToNotNull)))) r = test p r := by
        rw [DAG.scalarReduction.test_sound, Pred.test_ofConjuncts, Pred.dropRedundant_test,
            List.all_nil, Bool.true_and, hcs3]
      split
      · next hc3 =>
        rw [← hp3, Pred.isContradiction_sound _ r hc3]
        rfl
      · exact hp3

/-! ## Level 3: DAG Local Rules & Single Schedule-Ready Proved Pass -/

namespace DAG

private theorem filterNormalize_test_fun (p : Pred) :
    test p.normalizeFilter = test p :=
  funext (Pred.normalizeFilter_test p)

private def filterAggCall (a : AggCall) : AggCall :=
  { a with filter := a.filter.normalizeFilter }

private theorem filterAggCall_sound (a : AggCall) (t : Table) :
    (filterAggCall a).run t = a.run t := by
  simp [filterAggCall, AggCall.run, filterNormalize_test_fun]

private def filterGrouping (g : Grouping) : Grouping :=
  { g with calls := g.calls.map filterAggCall }

private theorem filterGrouping_sound (g : Grouping) (t : Table) :
    (filterGrouping g).run t = g.run t := by
  simp [filterGrouping, Grouping.run, List.map_map, Function.comp_def, filterAggCall_sound]

private def filterWindowFn : WindowFn → WindowFn
  | .aggregate a frame => .aggregate (filterAggCall a) frame
  | x => x

private theorem filterWindowFn_sound (ks : List SortKey) (t : Table) (r : Row) (i : Nat)
    (x : WindowFn) : (filterWindowFn x).run ks t r i = x.run ks t r i := by
  cases x <;> simp [filterWindowFn, WindowFn.run, filterAggCall_sound]

private def filterWindow (w : Window) : Window :=
  { w with functions := w.functions.map filterWindowFn }

private theorem filterWindow_sound (w : Window) (t : Table) :
    (filterWindow w).run t = w.run t := by
  simp [filterWindow, Window.run, List.map_map, Function.comp_def, filterWindowFn_sound]

private def filterModification : Modification → Modification
  | .update p es => .update p.normalizeFilter es
  | op => op

private theorem filterModification_sound (op : Modification) (old input : Table) :
    (filterModification op).run old input = op.run old input := by
  cases op <;> simp [filterModification, Modification.run, filterNormalize_test_fun]

private theorem filterPattern_sound (ps : List Pred) (t : Table) :
    matchSequence (ps.map Pred.normalizeFilter) t = matchSequence ps t := by
  simp [matchSequence, List.map_map, Function.comp_def, filterNormalize_test_fun]

private theorem filterJoin_sound (k : JoinKind) (p : Pred) (l r : Table) (limit : Option Nat) :
    joinRows k p.normalizeFilter l r limit = joinRows k p l r limit := by
  simp only [joinRows, filterNormalize_test_fun]

/-- Local DAG rule applying `Pred.normalizeFilter` to every predicate slot of every node. -/
def filterNormalizeRule : Local where
  apply _ n := match n with
    | .filter p i => .filter p.normalizeFilter i
    | .calc p es i => .calc p.normalizeFilter es i
    | .join k p i j => .join k p.normalizeFilter i j
    | .correlate k p fetch i j => .correlate k p.normalizeFilter fetch i j
    | .aggregate a i => .aggregate (filterGrouping a) i
    | .window w i => .window (filterWindow w) i
    | .matchRows ps i => .matchRows (ps.map Pred.normalizeFilter) i
    | .asofJoin a i j => .asofJoin { a with condition := a.condition.normalizeFilter } i j
    | .repeatUnion a i j => .repeatUnion { a with condition := a.condition.normalizeFilter } i j
    | .tableModify name op i => .tableModify name (filterModification op) i
    | .scan _ | .values _ _ | .tableFunctionScan _ | .project _ _
    | .sort _ _ _ _ | .exchange _ _ | .sortExchange _ _ _ | .uncollect _ _ _
    | .snapshot _ _ _ _ | .union _ _ _ | .minus _ _ _ | .intersect _ _ _
    | .tableSpool _ => n
  sound := by
    intro db g n
    cases n <;> simp only [Node.exec, filterNormalize_test_fun, filterJoin_sound,
      filterGrouping_sound, filterWindow_sound, filterPattern_sound, filterModification_sound,
      AsOf.run, Iteration.run]

/-- Combined local scalar normalization rule (expression + 3-valued predicate + filter-context). -/
def scalarNormalizeLocal : Local :=
  Local.batch [scalarReduction.localRule, filterNormalizeRule]

/-- Single schedule-ready proved `Pass` combining NULL-safe expression, 3-valued Boolean
absorption/factoring, and filter-context propagation/implication/contradiction rewrites. -/
def scalarNormalize : Pass :=
  scalarNormalizeLocal.toPass "scalarNormalize"

end DAG
end SummonDB
