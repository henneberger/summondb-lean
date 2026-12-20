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

private def isNullLit : Expr → Bool
  | .lit (.scalar .null) => true
  | _ => false

private theorem isNullLit_spec {e : Expr} (h : isNullLit e = true) :
    e = .lit (.scalar .null) := by
  unfold isNullLit at h
  split at h <;> simp_all

private def numLit? : Expr → Option ℚ
  | .lit (.scalar (.num c)) => some c
  | _ => none

private theorem numLit?_spec {e : Expr} {c : ℚ} (h : numLit? e = some c) :
    e = .lit (.scalar (.num c)) := by
  unfold numLit? at h
  split at h <;> simp_all

private def normalizeNotDistinct (a b : Expr) : Pred :=
  if a == b then .const true
  else if isNullLit b then .isNull a
  else if isNullLit a then .isNull b
  else .notDistinct a b

private def normalizeEq (a b : Expr) : Pred :=
  if isNullLit b || isNullLit a then .unknown else .eq a b

private def lit? : Expr → Option Cell
  | .lit v => some v
  | _ => none

private theorem lit?_spec {e : Expr} {v : Cell} (h : lit? e = some v) :
    e = .lit v := by
  unfold lit? at h
  split at h <;> simp_all

private def normalizeGt (a b : Expr) : Pred :=
  match lit? b with
  | some v => if !v.isOrderedScalar then .unknown else .gt a (.lit v)
  | none => match lit? a with
    | some v => if !v.isOrderedScalar then .unknown else .gt (.lit v) b
    | none => .gt a b

private def normalizeIsNullBin (e x y : Expr) : Pred :=
  match numLit? y with
  | some _ => if x.isNumericOrNull then .isNull x else .isNull e
  | none => match numLit? x with
    | some _ => if y.isNumericOrNull then .isNull y else .isNull e
    | none => .isNull e

private def normalizeIsNull (e : Expr) : Pred :=
  match e with
  | .abs x => if x.isNumericOrNull then .isNull x else .isNull e
  | .add x y => normalizeIsNullBin e x y
  | .mul x y => normalizeIsNullBin e x y
  | _ => .isNull e

/-- NULL-safe atomic predicate reductions that preserve exact 3-valued `Truth`. -/
def Pred.normalizeNullAtom : Pred → Pred
  | .notDistinct a b => normalizeNotDistinct a b
  | .eq a b => normalizeEq a b
  | .gt a b => normalizeGt a b
  | .isNull e => normalizeIsNull e
  | p => p

private theorem isNull_arith_eval (f : ℚ → ℚ → ℚ) (r : Row) (x : Expr) (c : ℚ)
    (hx : x.isNumericOrNull = true) :
    (Pred.isNull x).eval r = some (decide (Cell.arith f (x.eval r) (.num c) = .null)) := by
  rcases Expr.isNumericOrNull_spec r x hx with hnull | ⟨q, hnum⟩
  · simp [Pred.eval, hnull, Cell.arith, Cell.null, Cell.number?]
  · simp [Pred.eval, hnum, Cell.arith, Cell.num, Cell.number?, Cell.null]

private theorem normalizeNotDistinct_eval (r : Row) (a b : Expr) :
    (normalizeNotDistinct a b).eval r = (Pred.notDistinct a b).eval r := by
  unfold normalizeNotDistinct
  by_cases hab : (a == b) = true
  · rw [if_pos hab]
    have heq : a = b := eq_of_beq hab
    subst heq
    simp [Pred.eval]
  · rw [if_neg hab]
    by_cases hb : isNullLit b = true
    · rw [if_pos hb, isNullLit_spec hb]
      simp [Pred.eval, Expr.eval, Cell.null]
    · rw [if_neg hb]
      by_cases ha : isNullLit a = true
      · rw [if_pos ha, isNullLit_spec ha]
        simp [Pred.eval, Expr.eval, Cell.null, eq_comm]
      · rw [if_neg ha]

private theorem normalizeEq_eval (r : Row) (a b : Expr) :
    (normalizeEq a b).eval r = (Pred.eq a b).eval r := by
  unfold normalizeEq
  by_cases h : (isNullLit b || isNullLit a) = true
  · rw [if_pos h]
    simp only [Bool.or_eq_true] at h
    rcases h with hb | ha
    · rw [isNullLit_spec hb]; simp [Pred.eval, Expr.eval, Cell.sqlEq, Cell.null]
    · rw [isNullLit_spec ha]; simp [Pred.eval, Expr.eval, Cell.sqlEq, Cell.null]
  · rw [if_neg h]

private theorem normalizeGt_eval (r : Row) (a b : Expr) :
    (normalizeGt a b).eval r = (Pred.gt a b).eval r := by
  unfold normalizeGt
  cases hb : lit? b with
  | some v =>
    rw [lit?_spec hb]
    dsimp only
    by_cases hv : (!v.isOrderedScalar) = true
    · rw [if_pos hv]
      simp only [Bool.not_eq_true'] at hv
      simp [Pred.eval, Expr.eval, Cell.sqlGt, Cell.compare?_none_right _ hv]
    · rw [if_neg hv]
  | none =>
    cases ha : lit? a with
    | some v =>
      rw [lit?_spec ha]
      dsimp only
      by_cases hv : (!v.isOrderedScalar) = true
      · rw [if_pos hv]
        simp only [Bool.not_eq_true'] at hv
        simp [Pred.eval, Expr.eval, Cell.sqlGt, Cell.compare?_none_left hv]
      · rw [if_neg hv]
    | none => rfl

private theorem normalizeIsNullBin_eval (f : ℚ → ℚ → ℚ) (hcomm : ∀ a b, f a b = f b a)
    (r : Row) (e x y : Expr)
    (he : e.eval r = Cell.arith f (x.eval r) (y.eval r)) :
    (normalizeIsNullBin e x y).eval r = (Pred.isNull e).eval r := by
  unfold normalizeIsNullBin
  cases hy : numLit? y with
  | some c =>
    rw [numLit?_spec hy] at he
    by_cases hx : x.isNumericOrNull = true
    · rw [if_pos hx]
      simpa [Pred.eval, Expr.eval, he] using isNull_arith_eval f r x c hx
    · rw [if_neg hx]
  | none =>
    cases hx : numLit? x with
    | some c =>
      rw [numLit?_spec hx] at he
      by_cases hy' : y.isNumericOrNull = true
      · rw [if_pos hy']
        simpa [Pred.eval, Expr.eval, he, Cell.arith_comm f hcomm] using
          isNull_arith_eval f r y c hy'
      · rw [if_neg hy']
    | none => rfl

private theorem normalizeIsNull_eval (r : Row) (e : Expr) :
    (normalizeIsNull e).eval r = (Pred.isNull e).eval r := by
  cases e with
  | abs x =>
    dsimp only [normalizeIsNull]
    by_cases hx : x.isNumericOrNull = true
    · rw [if_pos hx]
      rcases Expr.isNumericOrNull_spec r x hx with hnull | ⟨q, hnum⟩
      · simp [Pred.eval, Expr.eval, hnull, Cell.absolute, Cell.null, Cell.number?]
      · simp only [Pred.eval, Expr.eval, hnum, Cell.absolute, Cell.num, Cell.number?, Cell.null]
        split <;> simp
    · rw [if_neg hx]
  | add x y => exact normalizeIsNullBin_eval (· + ·) add_comm r _ x y rfl
  | mul x y => exact normalizeIsNullBin_eval (· * ·) mul_comm r _ x y rfl
  | _ => rfl

theorem Pred.normalizeNullAtom_eval (r : Row) (p : Pred) :
    p.normalizeNullAtom.eval r = p.eval r := by
  cases p with
  | notDistinct a b => exact normalizeNotDistinct_eval r a b
  | eq a b => exact normalizeEq_eval r a b
  | gt a b => exact normalizeGt_eval r a b
  | isNull e => exact normalizeIsNull_eval r e
  | _ => rfl

private def asAnd? : Pred → Option (Pred × Pred)
  | .and a b => some (a, b)
  | _ => none

private def asOr? : Pred → Option (Pred × Pred)
  | .or a b => some (a, b)
  | _ => none

private def normalizeConnective (mkOp mkDual : Pred → Pred → Pred)
    (unOp? unDual? : Pred → Option (Pred × Pred))
    (complConst : Bool) (p q : Pred) : Pred :=
  if p == q then p
  else if q == .neg p && p.isBoolean then .const complConst
  else if p == .neg q && q.isBoolean then .const complConst
  else match unDual? q, unDual? p with
    | some (b, c), _ =>
        if p == b || p == c then p
        else if p.isBoolean && b == .neg p then mkOp p c
        else if p.isBoolean && c == .neg p then mkOp p b
        else match unDual? p with
          | some (d, e) =>
              if d == b then mkDual d (mkOp e c)
              else if d == c then mkDual d (mkOp e b)
              else if e == b then mkDual e (mkOp d c)
              else if e == c then mkDual e (mkOp d b)
              else mkOp p q
          | none => mkOp p q
    | none, some (b, c) =>
        if q == b || q == c then q
        else if q.isBoolean && b == .neg q then mkOp c q
        else if q.isBoolean && c == .neg q then mkOp b q
        else mkOp p q
    | none, none =>
        match unOp? p, unOp? q with
        | some (a, b), _ => if q == a || q == b then mkOp a b else mkOp p q
        | none, some (b, c) => if p == b || p == c then mkOp b c else mkOp p q
        | none, none => mkOp p q

private theorem normalizeConnective_eval
    (mkOp mkDual : Pred → Pred → Pred)
    (op dual : Truth → Truth → Truth)
    (unOp? unDual? : Pred → Option (Pred × Pred))
    (complConst : Bool)
    (hmkOp : ∀ r a b, (mkOp a b).eval r = op (a.eval r) (b.eval r))
    (hmkDual : ∀ r a b, (mkDual a b).eval r = dual (a.eval r) (b.eval r))
    (hunOp : ∀ {x a b}, unOp? x = some (a, b) → ∀ r, x.eval r = op (a.eval r) (b.eval r))
    (hunDual : ∀ {x a b}, unDual? x = some (a, b) → ∀ r, x.eval r = dual (a.eval r) (b.eval r))
    (h_idem : ∀ x, op x x = x)
    (h_comm : ∀ x y, op x y = op y x)
    (h_dual_comm : ∀ x y, dual x y = dual y x)
    (h_assoc : ∀ x y z, op (op x y) z = op x (op y z))
    (h_absorb : ∀ x y, op x (dual x y) = x)
    (h_distrib : ∀ a b c, op (dual a b) (dual a c) = dual a (op b c))
    (h_compl : ∀ v : Bool, op (some v) (Truth.neg (some v)) = some complConst)
    (h_dual_compl : ∀ (v : Bool) y, op (some v) (dual (Truth.neg (some v)) y) = op (some v) y)
    (r : Row) (p q : Pred) :
    (normalizeConnective mkOp mkDual unOp? unDual? complConst p q).eval r =
      op (p.eval r) (q.eval r) := by
  unfold normalizeConnective
  by_cases h1 : (p == q) = true
  · rw [if_pos h1]
    have hpq : p = q := eq_of_beq h1
    subst hpq
    simp [h_idem]
  · rw [if_neg h1]
    by_cases h2 : (q == .neg p && p.isBoolean) = true
    · rw [if_pos h2]
      simp only [Bool.and_eq_true, beq_iff_eq] at h2
      rcases h2 with ⟨rfl, hb⟩
      obtain ⟨v, hv⟩ := Pred.isBoolean_spec r p hb
      simp [Pred.eval, hv, h_compl]
    · rw [if_neg h2]
      by_cases h3 : (p == .neg q && q.isBoolean) = true
      · rw [if_pos h3]
        simp only [Bool.and_eq_true, beq_iff_eq] at h3
        rcases h3 with ⟨rfl, hb⟩
        obtain ⟨v, hv⟩ := Pred.isBoolean_spec r q hb
        simp [Pred.eval, hv, h_comm, h_compl]
      · rw [if_neg h3]
        cases hq : unDual? q with
        | some bc =>
          rcases bc with ⟨b, c⟩
          dsimp only
          have hqev := hunDual hq r
          by_cases ha : (p == b || p == c) = true
          · rw [if_pos ha]
            simp only [Bool.or_eq_true, beq_iff_eq] at ha
            rcases ha with rfl | rfl
            · rw [hqev, h_absorb]
            · rw [hqev, h_dual_comm (b.eval r), h_absorb]
          · rw [if_neg ha]
            by_cases hb1 : (p.isBoolean && b == .neg p) = true
            · rw [if_pos hb1]
              simp only [Bool.and_eq_true, beq_iff_eq] at hb1
              rcases hb1 with ⟨hbool, rfl⟩
              obtain ⟨v, hv⟩ := Pred.isBoolean_spec r p hbool
              rw [hmkOp, hqev, Pred.eval, hv, h_dual_compl]
            · rw [if_neg hb1]
              by_cases hc1 : (p.isBoolean && c == .neg p) = true
              · rw [if_pos hc1]
                simp only [Bool.and_eq_true, beq_iff_eq] at hc1
                rcases hc1 with ⟨hbool, rfl⟩
                obtain ⟨v, hv⟩ := Pred.isBoolean_spec r p hbool
                rw [hmkOp, hqev, Pred.eval, hv, h_dual_comm (b.eval r), h_dual_compl]
              · rw [if_neg hc1]
                cases hp : unDual? p with
                | none => exact hmkOp r p q
                | some de =>
                  rcases de with ⟨d, e⟩
                  dsimp only
                  have hpev := hunDual hp r
                  by_cases hdb : (d == b) = true
                  · rw [if_pos hdb]; have := eq_of_beq hdb; subst this
                    rw [hmkDual, hmkOp, hpev, hqev, h_distrib]
                  · rw [if_neg hdb]
                    by_cases hdc : (d == c) = true
                    · rw [if_pos hdc]; have := eq_of_beq hdc; subst this
                      rw [hmkDual, hmkOp, hpev, hqev, h_dual_comm (b.eval r), h_distrib]
                    · rw [if_neg hdc]
                      by_cases heb : (e == b) = true
                      · rw [if_pos heb]; have := eq_of_beq heb; subst this
                        rw [hmkDual, hmkOp, hpev, hqev, h_dual_comm (d.eval r), h_distrib]
                      · rw [if_neg heb]
                        by_cases hec : (e == c) = true
                        · rw [if_pos hec]; have := eq_of_beq hec; subst this
                          rw [hmkDual, hmkOp, hpev, hqev, h_dual_comm (d.eval r),
                            h_dual_comm (b.eval r), h_distrib]
                        · rw [if_neg hec]; exact hmkOp r p q
        | none =>
          cases hp : unDual? p with
          | some bc =>
            rcases bc with ⟨b, c⟩
            dsimp only
            have hpev := hunDual hp r
            by_cases ha : (q == b || q == c) = true
            · rw [if_pos ha]
              simp only [Bool.or_eq_true, beq_iff_eq] at ha
              rcases ha with rfl | rfl
              · rw [hpev, h_comm, h_absorb]
              · rw [hpev, h_comm, h_dual_comm (b.eval r), h_absorb]
            · rw [if_neg ha]
              by_cases hb1 : (q.isBoolean && b == .neg q) = true
              · rw [if_pos hb1]
                simp only [Bool.and_eq_true, beq_iff_eq] at hb1
                rcases hb1 with ⟨hbool, rfl⟩
                obtain ⟨v, hv⟩ := Pred.isBoolean_spec r q hbool
                rw [hmkOp, hpev, Pred.eval, hv, h_comm (c.eval r), h_comm _ (some v), h_dual_compl]
              · rw [if_neg hb1]
                by_cases hc1 : (q.isBoolean && c == .neg q) = true
                · rw [if_pos hc1]
                  simp only [Bool.and_eq_true, beq_iff_eq] at hc1
                  rcases hc1 with ⟨hbool, rfl⟩
                  obtain ⟨v, hv⟩ := Pred.isBoolean_spec r q hbool
                  rw [hmkOp, hpev, Pred.eval, hv, h_comm (b.eval r), h_comm _ (some v),
                    h_dual_comm (b.eval r), h_dual_compl]
                · rw [if_neg hc1]; exact hmkOp r p q
          | none =>
            cases hp' : unOp? p with
            | some ab =>
              rcases ab with ⟨a, b⟩
              dsimp only
              have hpev := hunOp hp' r
              by_cases hc : (q == a || q == b) = true
              · rw [if_pos hc]
                simp only [Bool.or_eq_true, beq_iff_eq] at hc
                rcases hc with rfl | rfl
                · rw [hmkOp, hpev, h_comm (op _ _), ← h_assoc, h_idem]
                · rw [hmkOp, hpev, h_assoc, h_idem]
              · rw [if_neg hc]; exact hmkOp r p q
            | none =>
              cases hq' : unOp? q with
              | some bc =>
                rcases bc with ⟨b, c⟩
                dsimp only
                have hqev := hunOp hq' r
                by_cases ha : (p == b || p == c) = true
                · rw [if_pos ha]
                  simp only [Bool.or_eq_true, beq_iff_eq] at ha
                  rcases ha with rfl | rfl
                  · rw [hmkOp, hqev, ← h_assoc, h_idem]
                  · rw [hmkOp, hqev, h_comm (p.eval r), h_assoc, h_idem]
                · rw [if_neg ha]; exact hmkOp r p q
              | none => exact hmkOp r p q

/-- Exact 3-valued Kleene Boolean absorption, idempotence, factoring, and guarded
two-valued complement simplifications on `and`. -/
def Pred.normalizeAnd (p q : Pred) : Pred :=
  normalizeConnective .and .or asAnd? asOr? false p q

theorem Pred.normalizeAnd_eval (r : Row) (p q : Pred) :
    (Pred.normalizeAnd p q).eval r = (Pred.and p q).eval r :=
  normalizeConnective_eval .and .or Truth.and Truth.or asAnd? asOr? false
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (by intro x a b h r; cases x <;> simp [asAnd?] at h; rcases h with ⟨rfl, rfl⟩; rfl)
    (by intro x a b h r; cases x <;> simp [asOr?] at h; rcases h with ⟨rfl, rfl⟩; rfl)
    truth_and_idem truth_and_comm truth_or_comm truth_and_assoc
    truth_and_or_absorb truth_and_or_distrib truth_and_neg_bool truth_and_or_neg_bool
    r p q

/-- Exact 3-valued Kleene Boolean absorption, idempotence, factoring, and guarded
two-valued complement simplifications on `or`. -/
def Pred.normalizeOr (p q : Pred) : Pred :=
  normalizeConnective .or .and asOr? asAnd? true p q

theorem Pred.normalizeOr_eval (r : Row) (p q : Pred) :
    (Pred.normalizeOr p q).eval r = (Pred.or p q).eval r :=
  normalizeConnective_eval .or .and Truth.or Truth.and asOr? asAnd? true
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (by intro x a b h r; cases x <;> simp [asOr?] at h; rcases h with ⟨rfl, rfl⟩; rfl)
    (by intro x a b h r; cases x <;> simp [asAnd?] at h; rcases h with ⟨rfl, rfl⟩; rfl)
    truth_or_idem truth_or_comm truth_and_comm truth_or_assoc
    truth_or_and_absorb truth_or_and_distrib truth_or_neg_bool truth_or_and_neg_bool
    r p q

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
  (p.reduce.normalizeNullAtom.normalizeArithCmp.normalizeBool).reduce

theorem Pred.reduceExtended_eval (r : Row) (p : Pred) :
    p.reduceExtended.eval r = p.eval r := by
  simp [reduceExtended, Pred.reduce_eval, Pred.normalizeNullAtom_eval,
    Pred.normalizeArithCmp_eval, Pred.normalizeBool_eval]

/-- Combined 3-valued scalar reduction for expressions and predicates via `DAG.Scalar`. -/
def DAG.scalarReduction : DAG.Scalar where
  expr := Expr.reduceExtended
  pred := Pred.reduceExtended
  expr_sound := Expr.reduceExtended_eval
  pred_sound := Pred.reduceExtended_eval

end SummonDB
