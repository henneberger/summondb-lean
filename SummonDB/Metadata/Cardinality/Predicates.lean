import SummonDB.Semantics.CellOrder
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
  | .alwaysFalse, _ => .alwaysFalse
  | .alwaysTrue, s => s
  | .alwaysUnknown, sq =>
    match sq with
    | .alwaysFalse => .alwaysFalse
    | .alwaysTrue => .alwaysUnknown
    | .alwaysUnknown | .alwaysUnsat | .maybe => .alwaysUnsat
  | .alwaysUnsat, sq =>
    match sq with
    | .alwaysFalse => .alwaysFalse
    | .alwaysTrue | .alwaysUnknown | .alwaysUnsat | .maybe => .alwaysUnsat
  | .maybe, sq =>
    match sq with
    | .alwaysFalse => .alwaysFalse
    | .alwaysTrue | .maybe => .maybe
    | .alwaysUnknown | .alwaysUnsat => .alwaysUnsat

def or : PredStatus → PredStatus → PredStatus
  | .alwaysTrue, _ => .alwaysTrue
  | .alwaysFalse, s => s
  | .alwaysUnknown, sq =>
    match sq with
    | .alwaysTrue => .alwaysTrue
    | .alwaysFalse | .alwaysUnknown => .alwaysUnknown
    | .alwaysUnsat => .alwaysUnsat
    | .maybe => .maybe
  | .alwaysUnsat, sq =>
    match sq with
    | .alwaysTrue => .alwaysTrue
    | .alwaysFalse | .alwaysUnknown | .alwaysUnsat => .alwaysUnsat
    | .maybe => .maybe
  | .maybe, sq =>
    match sq with
    | .alwaysTrue => .alwaysTrue
    | .alwaysFalse | .alwaysUnknown | .alwaysUnsat | .maybe => .maybe

theorem test_of_isTrue {s : PredStatus} {p : Pred}
    (ht : s.isTrue = true) (h : s.holds p) (r : Row) : test p r = true := by
  cases s <;> cases ht
  unfold test
  rw [h r]; rfl

theorem test_of_isUnsat {s : PredStatus} {p : Pred}
    (hu : s.isUnsat = true) (h : s.holds p) (r : Row) : test p r = false := by
  cases s <;> cases hu
  · unfold test; rw [h r]; rfl
  · unfold test; rw [h r]; rfl
  · exact h r

end PredStatus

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

private def PredStatus.accepts : PredStatus → Truth → Bool
  | .alwaysTrue, some true => true
  | .alwaysFalse, some false => true
  | .alwaysUnknown, none => true
  | .alwaysUnsat, none => true
  | .alwaysUnsat, some false => true
  | .maybe, _ => true
  | _, _ => false

private theorem PredStatus.holds_iff_accepts (s : PredStatus) (p : Pred) :
    s.holds p ↔ ∀ r, s.accepts (p.eval r) = true := by
  cases s with
  | alwaysTrue =>
    refine forall_congr' fun r => ?_
    cases p.eval r with
    | none => exact Iff.intro (fun h => by cases h) (fun h => by cases h)
    | some b =>
      cases b
      · exact Iff.intro (fun h => by cases h) (fun h => by cases h)
      · exact Iff.intro (fun _ => rfl) (fun _ => rfl)
  | alwaysFalse =>
    refine forall_congr' fun r => ?_
    cases p.eval r with
    | none => exact Iff.intro (fun h => by cases h) (fun h => by cases h)
    | some b =>
      cases b
      · exact Iff.intro (fun _ => rfl) (fun _ => rfl)
      · exact Iff.intro (fun h => by cases h) (fun h => by cases h)
  | alwaysUnknown =>
    refine forall_congr' fun r => ?_
    cases p.eval r with
    | none => exact Iff.intro (fun _ => rfl) (fun _ => rfl)
    | some b =>
      cases b
      · exact Iff.intro (fun h => by cases h) (fun h => by cases h)
      · exact Iff.intro (fun h => by cases h) (fun h => by cases h)
  | alwaysUnsat =>
    refine forall_congr' fun r => ?_
    cases h : p.eval r with
    | none => exact Iff.intro (fun _ => rfl) (fun _ => by simp only [test, h, Truth.accept, Option.getD_none])
    | some b =>
      cases b
      · exact Iff.intro (fun _ => rfl) (fun _ => by simp only [test, h, Truth.accept, Option.getD_some])
      · exact Iff.intro
          (fun h' => by simp only [test, h, Truth.accept, Option.getD_some] at h'; cases h')
          (fun h' => by cases h')
  | maybe =>
    exact Iff.intro (fun _ _ => rfl) (fun _ => trivial)

private theorem PredStatus.and_accepts :
    ∀ (sp sq : PredStatus) (tp tq : Truth),
      sp.accepts tp = true → sq.accepts tq = true → (sp.and sq).accepts (Truth.and tp tq) = true := by
  intro sp sq tp tq hp hq
  cases sp <;> cases sq <;> rcases tp with _ | (_ | _) <;> rcases tq with _ | (_ | _) <;>
    first | rfl | exact absurd hp Bool.false_ne_true | exact absurd hq Bool.false_ne_true

private theorem PredStatus.or_accepts :
    ∀ (sp sq : PredStatus) (tp tq : Truth),
      sp.accepts tp = true → sq.accepts tq = true → (sp.or sq).accepts (Truth.or tp tq) = true := by
  intro sp sq tp tq hp hq
  cases sp <;> cases sq <;> rcases tp with _ | (_ | _) <;> rcases tq with _ | (_ | _) <;>
    first | rfl | exact absurd hp Bool.false_ne_true | exact absurd hq Bool.false_ne_true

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

private def isNullCell : Cell → Bool
  | .scalar .null => true
  | _ => false

private theorem isNullCell_iff (c : Cell) : isNullCell c = true ↔ c = .null := by
  cases c with
  | scalar a =>
    cases a <;>
      first | exact Iff.intro (fun _ => rfl) (fun _ => rfl)
            | exact Iff.intro (fun h => by cases h) (fun h => by cases h)
  | array _ | record _ | map _ => exact Iff.intro (fun h => by cases h) (fun h => by cases h)

private theorem isNullCell_false_iff (c : Cell) : isNullCell c = false ↔ c ≠ .null := by
  cases c with
  | scalar a =>
    cases a <;>
      first | exact Iff.intro (fun h => by cases h) (fun h => absurd rfl h)
            | exact Iff.intro (fun _ h => by cases h) (fun _ => rfl)
  | array _ | record _ | map _ => exact Iff.intro (fun _ h => by cases h) (fun _ => rfl)

private def staticStatusEq (a b : Expr) : PredStatus :=
  match a with
  | .lit x =>
    if isNullCell x then .alwaysUnknown
    else match b with
      | .lit y =>
        if isNullCell y then .alwaysUnknown
        else if x == y then .alwaysTrue
        else .alwaysFalse
      | _ => .maybe
  | _ =>
    match b with
    | .lit y => if isNullCell y then .alwaysUnknown else .maybe
    | _ => .maybe

private def staticStatusGt (a b : Expr) : PredStatus :=
  match a with
  | .lit x =>
    if isNullCell x then .alwaysUnknown
    else match b with
      | .lit y =>
        if isNullCell y then .alwaysUnknown
        else PredStatus.ofTruth (x.sqlGt y)
      | _ => .maybe
  | _ =>
    match b with
    | .lit y => if isNullCell y then .alwaysUnknown else .maybe
    | _ => if a == b then .alwaysUnsat else .maybe

/-- Sound static truth-value classification of a SQL 3-valued predicate. -/
def Pred.staticStatus : Pred → PredStatus
  | .const true => .alwaysTrue
  | .const false => .alwaysFalse
  | .unknown => .alwaysUnknown
  | .isNull (.lit c) => if isNullCell c then .alwaysTrue else .alwaysFalse
  | .isNull _ => .maybe
  | .notDistinct a b =>
    if a == b then .alwaysTrue
    else match a with
      | .lit x =>
        match b with
        | .lit y => if x == y then .alwaysTrue else .alwaysFalse
        | _ => .maybe
      | _ => .maybe
  | .eq a b => staticStatusEq a b
  | .gt a b => staticStatusGt a b
  | .neg p => p.staticStatus.neg
  | .and p q => p.staticStatus.and q.staticStatus
  | .or p q => p.staticStatus.or q.staticStatus

private theorem eq_lit_status_sound (x y : Cell) (hx : x ≠ .null) (hy : y ≠ .null) :
    (if x == y then PredStatus.alwaysTrue else PredStatus.alwaysFalse).holds (.eq (.lit x) (.lit y)) := by
  by_cases hxy : x == y
  · have heq : x = y := eq_of_beq hxy
    simp only [hxy, ↓reduceIte]
    intro r
    simp only [Pred.eval, Expr.eval, Cell.sqlEq, heq, hy, or_self, ↓reduceIte, decide_true]
  · have hne : x ≠ y := fun h => hxy (by rw [h]; exact beq_self_eq_true y)
    simp only [hxy, ↓reduceIte]
    intro r
    simp only [Pred.eval, Expr.eval, Cell.sqlEq, hx, hy, or_self, ↓reduceIte, hne, decide_false]

private theorem gt_lit_status_sound (x y : Cell) :
    (PredStatus.ofTruth (x.sqlGt y)).holds (.gt (.lit x) (.lit y)) := by
  cases hg : x.sqlGt y with
  | none => intro r; simp only [PredStatus.ofTruth, PredStatus.holds, Pred.eval, Expr.eval, hg]
  | some b =>
    cases b <;> (intro r; simp only [PredStatus.ofTruth, PredStatus.holds, Pred.eval, Expr.eval, hg])

private theorem staticStatusEq_sound (a b : Expr) :
    (staticStatusEq a b).holds (.eq a b) := by
  cases a with
  | lit x =>
    cases hx : isNullCell x with
    | true =>
      have hx' : x = .null := (isNullCell_iff x).1 hx
      simp only [staticStatusEq, hx, ↓reduceIte]
      intro r
      simp only [Pred.eval, Expr.eval, Cell.sqlEq, hx', true_or, ↓reduceIte]
    | false =>
      have hx' : x ≠ .null := (isNullCell_false_iff x).1 hx
      cases b with
      | lit y =>
        cases hy : isNullCell y with
        | true =>
          have hy' : y = .null := (isNullCell_iff y).1 hy
          simp only [staticStatusEq, hx, hy, Bool.false_eq_true, ↓reduceIte]
          intro r
          simp only [Pred.eval, Expr.eval, Cell.sqlEq, hy', or_true, ↓reduceIte]
        | false =>
          have hy' : y ≠ .null := (isNullCell_false_iff y).1 hy
          simp only [staticStatusEq, hx, hy, Bool.false_eq_true, ↓reduceIte]
          exact eq_lit_status_sound x y hx' hy'
      | col _ | abs _ | add _ _ | mul _ _ | call _ _ _ =>
        simp only [staticStatusEq, hx, Bool.false_eq_true, ↓reduceIte]; trivial
  | col _ | abs _ | add _ _ | mul _ _ | call _ _ _ =>
    cases b with
    | lit y =>
      cases hy : isNullCell y with
      | true =>
        have hy' : y = .null := (isNullCell_iff y).1 hy
        simp only [staticStatusEq, hy, ↓reduceIte]
        intro r
        simp only [Pred.eval, Expr.eval, Cell.sqlEq, hy', or_true, ↓reduceIte]
      | false =>
        simp only [staticStatusEq, hy, Bool.false_eq_true, ↓reduceIte]; trivial
    | col _ | abs _ | add _ _ | mul _ _ | call _ _ _ =>
      simp only [staticStatusEq]; trivial

private theorem staticStatusGt_self_unsat (a b : Expr) (h : (a == b) = true) :
    (PredStatus.alwaysUnsat).holds (.gt a b) := by
  have heq : a = b := eq_of_beq h
  rw [heq]
  intro r
  simp only [test, Pred.eval, Truth.accept]
  cases hgt : Cell.sqlGt _ _ with
  | none => rfl
  | some bv =>
    cases bv
    · rfl
    · exact absurd hgt (Cell.sqlGt_irrefl _)

private theorem staticStatusGt_sound (a b : Expr) :
    (staticStatusGt a b).holds (.gt a b) := by
  cases a with
  | lit x =>
    cases hx : isNullCell x with
    | true =>
      have hx' : x = .null := (isNullCell_iff x).1 hx
      simp only [staticStatusGt, hx, ↓reduceIte]
      intro r
      simp only [Pred.eval, Expr.eval, hx', Cell.null, Cell.sqlGt, cell_compare_null_left]; rfl
    | false =>
      cases b with
      | lit y =>
        cases hy : isNullCell y with
        | true =>
          have hy' : y = .null := (isNullCell_iff y).1 hy
          simp only [staticStatusGt, hx, hy, Bool.false_eq_true, ↓reduceIte]
          intro r
          simp only [Pred.eval, Expr.eval, hy', Cell.null, Cell.sqlGt, cell_compare_null_right]; rfl
        | false =>
          simp only [staticStatusGt, hx, hy, Bool.false_eq_true, ↓reduceIte]
          exact gt_lit_status_sound x y
      | col _ | abs _ | add _ _ | mul _ _ | call _ _ _ =>
        simp only [staticStatusGt, hx, Bool.false_eq_true, ↓reduceIte]; trivial
  | col _ | abs _ | add _ _ | mul _ _ | call _ _ _ =>
    cases b with
    | lit y =>
      cases hy : isNullCell y with
      | true =>
        have hy' : y = .null := (isNullCell_iff y).1 hy
        simp only [staticStatusGt, hy, ↓reduceIte]
        intro r
        simp only [Pred.eval, Expr.eval, hy', Cell.null, Cell.sqlGt, cell_compare_null_right]; rfl
      | false =>
        simp only [staticStatusGt, hy, Bool.false_eq_true, ↓reduceIte]; trivial
    | col _ | abs _ | add _ _ | mul _ _ | call _ _ _ =>
      dsimp only [staticStatusGt]
      split
      · rename_i heq; exact staticStatusGt_self_unsat _ _ heq
      · trivial

theorem Pred.staticStatus_sound (p : Pred) : p.staticStatus.holds p := by
  induction p with
  | const b => cases b <;> intro r <;> rfl
  | unknown => intro r; rfl
  | isNull a =>
    cases a with
    | lit c =>
      cases hc : isNullCell c with
      | true =>
        have heq : c = .null := (isNullCell_iff c).1 hc
        rw [show (Pred.isNull (.lit c)).staticStatus = .alwaysTrue by simp only [staticStatus, hc, ↓reduceIte]]
        intro r
        simp only [Pred.eval, Expr.eval, heq, decide_true]
      | false =>
        have hne : c ≠ .null := (isNullCell_false_iff c).1 hc
        rw [show (Pred.isNull (.lit c)).staticStatus = .alwaysFalse by simp only [staticStatus, hc, Bool.false_eq_true, ↓reduceIte]]
        intro r
        simp only [Pred.eval, Expr.eval, hne, decide_false]
    | col _ | abs _ | add _ _ | mul _ _ | call _ _ _ => trivial
  | notDistinct a b =>
    by_cases hab : a == b
    · have h : a = b := eq_of_beq hab
      subst h
      rw [show (Pred.notDistinct a a).staticStatus = .alwaysTrue by simp only [staticStatus, hab, ↓reduceIte]]
      intro r
      simp only [Pred.eval, decide_true]
    · simp only [staticStatus, hab, ↓reduceIte]
      cases a with
      | lit x =>
        cases b with
        | lit y =>
          by_cases hxy : x == y
          · have heq : x = y := eq_of_beq hxy
            simp only [hxy, ↓reduceIte]
            intro r
            simp only [Pred.eval, Expr.eval, heq, decide_true]
          · simp only [hxy, Bool.false_eq_true, ↓reduceIte]
            intro r
            have hne : x ≠ y := fun h => hxy (by rw [h]; exact beq_self_eq_true y)
            simp only [Pred.eval, Expr.eval, hne, decide_false]
        | _ => trivial
      | _ => trivial
  | eq a b => exact staticStatusEq_sound a b
  | gt a b => exact staticStatusGt_sound a b
  | neg p ih =>
    dsimp only [staticStatus]
    cases hs : p.staticStatus with
    | alwaysTrue =>
      rw [hs] at ih; intro r
      show Truth.neg (p.eval r) = some false
      rw [ih r]; rfl
    | alwaysFalse =>
      rw [hs] at ih; intro r
      show Truth.neg (p.eval r) = some true
      rw [ih r]; rfl
    | alwaysUnknown =>
      rw [hs] at ih; intro r
      show Truth.neg (p.eval r) = none
      rw [ih r]; rfl
    | alwaysUnsat => trivial
    | maybe => trivial
  | and p q ihp ihq => exact PredStatus.and_sound ihp ihq
  | or p q ihp ihq => exact PredStatus.or_sound ihp ihq

theorem Pred.test_of_alwaysTrue {p : Pred} (h : p.staticStatus.isTrue = true) (r : Row) :
    test p r = true :=
  PredStatus.test_of_isTrue h (Pred.staticStatus_sound p) r

theorem Pred.test_of_alwaysUnsat {p : Pred} (h : p.staticStatus.isUnsat = true) (r : Row) :
    test p r = false :=
  PredStatus.test_of_isUnsat h (Pred.staticStatus_sound p) r

end SummonDB
