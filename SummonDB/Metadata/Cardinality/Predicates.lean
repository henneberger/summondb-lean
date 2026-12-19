import SummonDB.Metadata.Cardinality.Bounds

namespace SummonDB

/-- Sound 3-valued static classification of predicates for cardinality transfer. -/
inductive PredStatus where
  | alwaysTrue
  | alwaysFalse
  | alwaysUnknown
  | alwaysUnsat
  | maybe
  deriving Repr, DecidableEq, Hashable

namespace PredStatus

def holds (s : PredStatus) (p : Pred) : Prop :=
  match s with
  | .alwaysTrue => ∀ r, p.eval r = some true
  | .alwaysFalse => ∀ r, p.eval r = some false
  | .alwaysUnknown => ∀ r, p.eval r = none
  | .alwaysUnsat => ∀ r, test p r = false
  | .maybe => True

def isTrue : PredStatus → Bool
  | .alwaysTrue => true
  | _ => false

def isUnsat : PredStatus → Bool
  | .alwaysFalse | .alwaysUnknown | .alwaysUnsat => true
  | _ => false

def neg : PredStatus → PredStatus
  | .alwaysTrue => .alwaysFalse
  | .alwaysFalse => .alwaysTrue
  | .alwaysUnknown => .alwaysUnknown
  | .alwaysUnsat | .maybe => .maybe

def and : PredStatus → PredStatus → PredStatus
  | .alwaysFalse, _ | _, .alwaysFalse => .alwaysFalse
  | .alwaysTrue, s | s, .alwaysTrue => s
  | .alwaysUnknown, _ | _, .alwaysUnknown => .alwaysUnsat
  | .alwaysUnsat, _ | _, .alwaysUnsat => .alwaysUnsat
  | .maybe, .maybe => .maybe

def or : PredStatus → PredStatus → PredStatus
  | .alwaysTrue, _ | _, .alwaysTrue => .alwaysTrue
  | .alwaysFalse, s | s, .alwaysFalse => s
  | .alwaysUnknown, .alwaysUnknown => .alwaysUnknown
  | .alwaysUnknown, .alwaysUnsat | .alwaysUnsat, .alwaysUnknown
  | .alwaysUnsat, .alwaysUnsat => .alwaysUnsat
  | _, _ => .maybe

theorem test_of_isTrue {s : PredStatus} {p : Pred}
    (ht : s.isTrue = true) (h : s.holds p) (r : Row) : test p r = true := by
  cases s <;> simp [isTrue] at ht
  simp [test, holds] at h ⊢
  rw [h r]; rfl

theorem test_of_isUnsat {s : PredStatus} {p : Pred}
    (hu : s.isUnsat = true) (h : s.holds p) (r : Row) : test p r = false := by
  cases s <;> simp [isUnsat] at hu
  · simp [test, Truth.accept, h r]
  · simp [test, Truth.accept, h r]
  · exact h r

end PredStatus

private theorem compareLex_refl_uint8 :
    ∀ (bs : List UInt8), List.compareLex (fun x y => compareOfLessAndEq x y) bs bs = .eq
  | [] => rfl
  | b :: bs => by
    have hlt : ¬(b < b) := by
      rw [UInt8.lt_iff_toNat_lt]
      exact Nat.lt_irrefl _
    have hcmp : compareOfLessAndEq b b = .eq := by
      simp [compareOfLessAndEq, hlt]
    unfold List.compareLex
    rw [hcmp]
    exact compareLex_refl_uint8 bs

private theorem cell_compare_refl_ne_gt (c : Cell) : c.sqlGt c ≠ some true := by
  unfold Cell.sqlGt Cell.compare?
  cases c with
  | scalar a =>
    cases a with
    | null => simp
    | num q => simp
    | text s => simp [compare, compareOfLessAndEq, lt_irrefl]
    | bool b => cases b <;> simp [compare]
    | binary bs => simp [compare, compareLex_refl_uint8]
    | date d => simp [compare, compareOfLessAndEq, lt_irrefl]
    | timestamp t => simp [compare, compareOfLessAndEq, lt_irrefl]
    | interval i => simp [compare, compareOfLessAndEq, lt_irrefl]
  | array _ | record _ | map _ => simp

private theorem cell_compare_null_left (c : Cell) : (Cell.scalar .null).compare? c = none := by
  rfl

private theorem cell_compare_null_right (c : Cell) : c.compare? (.scalar .null) = none := by
  cases c with
  | scalar a => cases a <;> rfl
  | array _ | record _ | map _ => rfl

def PredStatus.ofTruth : Truth → PredStatus
  | some true => .alwaysTrue
  | some false => .alwaysFalse
  | none => .alwaysUnknown

private def PredStatus.accepts (s : PredStatus) (t : Truth) : Bool :=
  match s with
  | .alwaysTrue => t == some true
  | .alwaysFalse => t == some false
  | .alwaysUnknown => t == none
  | .alwaysUnsat => !Truth.accept t
  | .maybe => true

private theorem PredStatus.holds_iff_accepts (s : PredStatus) (p : Pred) :
    s.holds p ↔ ∀ r, s.accepts (p.eval r) = true := by
  cases s with
  | alwaysTrue => simp [holds, accepts]
  | alwaysFalse => simp [holds, accepts]
  | alwaysUnknown => simp [holds, accepts]
  | alwaysUnsat => simp [holds, accepts, test]
  | maybe => simp [holds, accepts]

private theorem PredStatus.and_accepts :
    ∀ (sp sq : PredStatus) (tp tq : Truth),
      sp.accepts tp = true → sq.accepts tq = true → (sp.and sq).accepts (Truth.and tp tq) = true := by
  intro sp sq tp tq
  cases sp <;> cases sq <;> cases tp with
  | none => cases tq with | none => decide | some b => cases b <;> decide
  | some a => cases a <;> cases tq with | none => decide | some b => cases b <;> decide

private theorem PredStatus.or_accepts :
    ∀ (sp sq : PredStatus) (tp tq : Truth),
      sp.accepts tp = true → sq.accepts tq = true → (sp.or sq).accepts (Truth.or tp tq) = true := by
  intro sp sq tp tq
  cases sp <;> cases sq <;> cases tp with
  | none => cases tq with | none => decide | some b => cases b <;> decide
  | some a => cases a <;> cases tq with | none => decide | some b => cases b <;> decide

theorem PredStatus.and_sound {sp sq : PredStatus} {p q : Pred}
    (hp : sp.holds p) (hq : sq.holds q) : (sp.and sq).holds (.and p q) := by
  rw [holds_iff_accepts] at hp hq ⊢
  intro r
  exact and_accepts sp sq (p.eval r) (q.eval r) (hp r) (hq r)

theorem PredStatus.or_sound {sp sq : PredStatus} {p q : Pred}
    (hp : sp.holds p) (hq : sq.holds q) : (sp.or sq).holds (.or p q) := by
  rw [holds_iff_accepts] at hp hq ⊢
  intro r
  exact or_accepts sp sq (p.eval r) (q.eval r) (hp r) (hq r)

/-- Sound static truth-value classification of a SQL 3-valued predicate. -/
def Pred.staticStatus : Pred → PredStatus
  | .const true => .alwaysTrue
  | .const false => .alwaysFalse
  | .unknown => .alwaysUnknown
  | .isNull (.lit c) => if c == .null then .alwaysTrue else .alwaysFalse
  | .isNull _ => .maybe
  | .notDistinct a b =>
    if a == b then .alwaysTrue
    else match a, b with
      | .lit x, .lit y => if x == y then .alwaysTrue else .alwaysFalse
      | _, _ => .maybe
  | .eq a b =>
    match a, b with
    | .lit (.scalar .null), _ | _, .lit (.scalar .null) => .alwaysUnknown
    | .lit x, .lit y => if x == y then .alwaysTrue else .alwaysFalse
    | _, _ => .maybe
  | .gt a b =>
    match a, b with
    | .lit (.scalar .null), _ | _, .lit (.scalar .null) => .alwaysUnknown
    | .lit x, .lit y => PredStatus.ofTruth (x.sqlGt y)
    | _, _ => if a == b then .alwaysUnsat else .maybe
  | .neg p => p.staticStatus.neg
  | .and p q => p.staticStatus.and q.staticStatus
  | .or p q => p.staticStatus.or q.staticStatus

private theorem eq_lit_status_sound (x y : Cell) (hx : x ≠ .null) (hy : y ≠ .null) :
    (if x == y then PredStatus.alwaysTrue else PredStatus.alwaysFalse).holds (.eq (.lit x) (.lit y)) := by
  by_cases hxy : x == y
  · have heq : x = y := eq_of_beq hxy
    simp [hxy, heq, hy, PredStatus.holds, Pred.eval, Expr.eval, Cell.sqlEq]
  · have hne : x ≠ y := fun h => hxy (by simp [h])
    simp [hxy, hne, hx, hy, PredStatus.holds, Pred.eval, Expr.eval, Cell.sqlEq]

private theorem gt_lit_status_sound (x y : Cell) :
    (PredStatus.ofTruth (x.sqlGt y)).holds (.gt (.lit x) (.lit y)) := by
  cases hg : x.sqlGt y with
  | none => intro r; simpa [PredStatus.ofTruth, Pred.eval, Expr.eval] using hg
  | some b => cases b <;> (intro r; simpa [PredStatus.ofTruth, Pred.eval, Expr.eval] using hg)

theorem Pred.staticStatus_sound (p : Pred) : p.staticStatus.holds p := by
  induction p with
  | const b => cases b <;> intro r <;> rfl
  | unknown => intro r; rfl
  | isNull a =>
    cases a with
    | lit c =>
      by_cases hc : c == .null
      · have heq : c = .null := eq_of_beq hc
        simp [staticStatus, hc, heq, PredStatus.holds, Pred.eval, Expr.eval]
      · have hne : c ≠ .null := fun h => hc (by simp [h])
        simp [staticStatus, hc, hne, PredStatus.holds, Pred.eval, Expr.eval]
    | col _ | abs _ | add _ _ | mul _ _ => trivial
  | notDistinct a b =>
    by_cases hab : a == b
    · have h : a = b := eq_of_beq hab
      subst h
      simp [staticStatus, PredStatus.holds, Pred.eval]
    · simp only [staticStatus, hab, ↓reduceIte]
      cases a with
      | lit x =>
        cases b with
        | lit y =>
          by_cases hxy : x == y
          · have heq : x = y := eq_of_beq hxy
            simp [hxy, heq, PredStatus.holds, Pred.eval, Expr.eval]
          · have hne : x ≠ y := fun h => hxy (by simp [h])
            simp [hxy, hne, PredStatus.holds, Pred.eval, Expr.eval]
        | _ => trivial
      | _ => trivial
  | eq a b =>
    cases a with
    | lit x =>
      cases x with
      | scalar ax =>
        cases ax with
        | null =>
          simp only [staticStatus, PredStatus.holds]
          intro r; simp [Pred.eval, Expr.eval, Cell.sqlEq, Cell.null]
        | num _ | bool _ | text _ | binary _ | date _ | timestamp _ | interval _ =>
          cases b with
          | lit y =>
            cases y with
            | scalar ay =>
              cases ay with
              | null =>
                simp only [staticStatus, PredStatus.holds]
                intro r; simp [Pred.eval, Expr.eval, Cell.sqlEq, Cell.null]
              | num _ | bool _ | text _ | binary _ | date _ | timestamp _ | interval _ =>
                dsimp only [staticStatus]
                exact eq_lit_status_sound _ _ (by simp [Cell.null]) (by simp [Cell.null])
            | array _ | record _ | map _ =>
              dsimp only [staticStatus]
              exact eq_lit_status_sound _ _ (by simp [Cell.null]) (by simp [Cell.null])
          | col _ | abs _ | add _ _ | mul _ _ => trivial
      | array _ | record _ | map _ =>
        cases b with
        | lit y =>
          cases y with
          | scalar ay =>
            cases ay with
            | null =>
              simp only [staticStatus, PredStatus.holds]
              intro r; simp [Pred.eval, Expr.eval, Cell.sqlEq, Cell.null]
            | num _ | bool _ | text _ | binary _ | date _ | timestamp _ | interval _ =>
              dsimp only [staticStatus]
              exact eq_lit_status_sound _ _ (by simp [Cell.null]) (by simp [Cell.null])
          | array _ | record _ | map _ =>
            dsimp only [staticStatus]
            exact eq_lit_status_sound _ _ (by simp [Cell.null]) (by simp [Cell.null])
        | col _ | abs _ | add _ _ | mul _ _ => trivial
    | col _ | abs _ | add _ _ | mul _ _ =>
      cases b with
      | lit y =>
        cases y with
        | scalar ay =>
          cases ay with
          | null =>
            simp only [staticStatus, PredStatus.holds]
            intro r; simp [Pred.eval, Expr.eval, Cell.sqlEq, Cell.null]
          | num _ | bool _ | text _ | binary _ | date _ | timestamp _ | interval _ => trivial
        | array _ | record _ | map _ => trivial
      | col _ | abs _ | add _ _ | mul _ _ => trivial
  | gt a b =>
    cases a with
    | lit x =>
      cases x with
      | scalar ax =>
        cases ax with
        | null =>
          simp only [staticStatus, PredStatus.holds]
          intro r; simp [Pred.eval, Expr.eval, Cell.sqlGt, cell_compare_null_left]
        | num _ | bool _ | text _ | binary _ | date _ | timestamp _ | interval _ =>
          cases b with
          | lit y =>
            cases y with
            | scalar ay =>
              cases ay with
              | null =>
                simp only [staticStatus, PredStatus.holds]
                intro r; simp [Pred.eval, Expr.eval, Cell.sqlGt, cell_compare_null_right]
              | num _ | bool _ | text _ | binary _ | date _ | timestamp _ | interval _ =>
                dsimp only [staticStatus]
                exact gt_lit_status_sound _ _
            | array _ | record _ | map _ =>
              dsimp only [staticStatus]
              exact gt_lit_status_sound _ _
          | col _ | abs _ | add _ _ | mul _ _ => simp [staticStatus, PredStatus.holds]
      | array _ | record _ | map _ =>
        cases b with
        | lit y =>
          cases y with
          | scalar ay =>
            cases ay with
            | null =>
              simp only [staticStatus, PredStatus.holds]
              intro r; simp [Pred.eval, Expr.eval, Cell.sqlGt, cell_compare_null_right]
            | num _ | bool _ | text _ | binary _ | date _ | timestamp _ | interval _ =>
              dsimp only [staticStatus]
              exact gt_lit_status_sound _ _
          | array _ | record _ | map _ =>
            dsimp only [staticStatus]
            exact gt_lit_status_sound _ _
        | col _ | abs _ | add _ _ | mul _ _ => simp [staticStatus, PredStatus.holds]
    | col _ | abs _ | add _ _ | mul _ _ =>
      cases b with
      | lit y =>
        cases y with
        | scalar ay =>
          cases ay with
          | null =>
            simp only [staticStatus, PredStatus.holds]
            intro r; simp [Pred.eval, Expr.eval, Cell.sqlGt, cell_compare_null_right]
          | num _ | bool _ | text _ | binary _ | date _ | timestamp _ | interval _ =>
            simp [staticStatus, PredStatus.holds]
        | array _ | record _ | map _ => simp [staticStatus, PredStatus.holds]
      | col _ | abs _ | add _ _ | mul _ _ =>
        dsimp only [staticStatus]
        split
        · rename_i heq
          have h : _ = _ := eq_of_beq heq
          rw [h]
          intro r
          simp only [test, Pred.eval, Truth.accept]
          cases hgt : Cell.sqlGt _ _ with
          | none => rfl
          | some bv =>
            cases bv
            · rfl
            · exact absurd hgt (cell_compare_refl_ne_gt _)
        · trivial
  | neg p ih =>
    cases hs : p.staticStatus <;> rw [hs] at ih <;> simp [staticStatus, hs, PredStatus.neg, PredStatus.holds]
    · intro r; simp [Pred.eval, Truth.neg, ih r]
    · intro r; simp [Pred.eval, Truth.neg, ih r]
    · intro r; simp [Pred.eval, Truth.neg, ih r]
  | and p q ihp ihq => exact PredStatus.and_sound ihp ihq
  | or p q ihp ihq => exact PredStatus.or_sound ihp ihq

theorem Pred.test_of_alwaysTrue {p : Pred} (h : p.staticStatus.isTrue = true) (r : Row) :
    test p r = true :=
  PredStatus.test_of_isTrue h (Pred.staticStatus_sound p) r

theorem Pred.test_of_alwaysUnsat {p : Pred} (h : p.staticStatus.isUnsat = true) (r : Row) :
    test p r = false :=
  PredStatus.test_of_isUnsat h (Pred.staticStatus_sound p) r

end SummonDB
