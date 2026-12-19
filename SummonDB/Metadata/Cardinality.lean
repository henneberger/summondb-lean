import SummonDB.Metadata.Properties
import SummonDB.Semantics.Predicates

namespace SummonDB

/-!
# Certified Cardinality Bounds

Provably sound lower and upper row-count bounds for relational DAG nodes,
lifted through `SummonDB.DAG.Property` and `SummonDB.DAG.Property.correct`.
Unlike estimated `Stats`, every `CardBound` derived here is a theorem about
actual `Node.exec` output lengths under explicit `TableBounds` assumptions.
-/

/-- Certified lower and optional upper bound on a table's row count. -/
structure CardBound where
  lower : Nat := 0
  upper : Option Nat := none
  deriving Repr, DecidableEq, Hashable

namespace CardBound

instance : Inhabited CardBound := ⟨{}⟩

/-- Conservative top bound (`0 ≤ |t| < ∞`), valid for every table. -/
def unknown : CardBound := { lower := 0, upper := none }

/-- Exact row count (`|t| = n`). -/
def exact (n : Nat) : CardBound := { lower := n, upper := some n }

/-- Upper-bounded table (`0 ≤ |t| ≤ u`). -/
def atMost (u : Nat) : CardBound := { lower := 0, upper := some u }

/-- Lower-bounded table (`l ≤ |t|`). -/
def atLeast (l : Nat) : CardBound := { lower := l, upper := none }

/-- Bounded interval (`l ≤ |t| ≤ u`). -/
def between (l u : Nat) : CardBound := { lower := l, upper := some u }

/-- Optional upper-bound addition (`∞ + x = ∞`). -/
def optAdd : Option Nat → Option Nat → Option Nat
  | some a, some b => some (a + b)
  | _, _ => none

/-- Optional upper-bound multiplication (`0 * ∞ = 0`, `∞ * 0 = 0`). -/
def optMul : Option Nat → Option Nat → Option Nat
  | some 0, _ | _, some 0 => some 0
  | some a, some b => some (a * b)
  | _, _ => none

/-- Optional upper-bound minimum (`min a ∞ = a`). -/
def optMin : Option Nat → Option Nat → Option Nat
  | some a, some b => some (min a b)
  | some a, none => some a
  | none, some b => some b
  | none, none => none

/-- Optional upper-bound maximum (`max a ∞ = ∞`). -/
def optMax : Option Nat → Option Nat → Option Nat
  | some a, some b => some (max a b)
  | _, _ => none

/-- Semantics of a certified cardinality bound on a materialized table. -/
def holds (b : CardBound) (t : Table) : Prop :=
  b.lower ≤ t.length ∧ ∀ u, b.upper = some u → t.length ≤ u

/-- Refinement order: `b₁` is at least as tight as `b₂`. -/
def subsumes (b₁ b₂ : CardBound) : Prop :=
  b₂.lower ≤ b₁.lower ∧ ∀ u₂, b₂.upper = some u₂ → ∃ u₁, b₁.upper = some u₁ ∧ u₁ ≤ u₂

/-- Intersection (tightest combined bound) of two bounds on the same table. -/
def meet (a b : CardBound) : CardBound :=
  { lower := max a.lower b.lower, upper := optMin a.upper b.upper }

/-- Conservative join (weakest common bound) of two bounds. -/
def join (a b : CardBound) : CardBound :=
  { lower := min a.lower b.lower, upper := optMax a.upper b.upper }

/-- Pointwise addition of bounds (`|t₁| + |t₂|`). -/
def add (a b : CardBound) : CardBound :=
  { lower := a.lower + b.lower, upper := optAdd a.upper b.upper }

/-- Pointwise multiplication of bounds (`|t₁| * |t₂|`). -/
def mul (a b : CardBound) : CardBound :=
  { lower := a.lower * b.lower, upper := optMul a.upper b.upper }

/-- Query: table is guaranteed empty (`|t| = 0`). -/
def isEmpty (b : CardBound) : Bool := b.upper == some 0

/-- Query: table is guaranteed non-empty (`|t| ≥ 1`). -/
def isNonEmpty (b : CardBound) : Bool := b.lower > 0

/-- Query: table has at most one row (`|t| ≤ 1`). -/
def atMostOne (b : CardBound) : Bool := b.upper.any (· ≤ 1)

/-- Query: table has exactly one row (`|t| = 1`). -/
def isSingleton (b : CardBound) : Bool := b.lower == 1 && b.upper == some 1

/-- Query: table has a certified exact cardinality. -/
def exact? (b : CardBound) : Option Nat :=
  match b.upper with
  | some u => if b.lower == u then some u else none
  | none => none

theorem holds_unknown (t : Table) : unknown.holds t := by
  exact ⟨Nat.zero_le _, fun _ h => by cases h⟩

theorem holds_default (t : Table) : (default : CardBound).holds t :=
  holds_unknown t

theorem holds_exact (t : Table) : (exact t.length).holds t :=
  ⟨Nat.le_refl _, fun _ h => by cases h; exact Nat.le_refl _⟩

theorem holds_of_subsumes {b₁ b₂ : CardBound} {t : Table}
    (hs : b₁.subsumes b₂) (h : b₁.holds t) : b₂.holds t := by
  refine ⟨Nat.le_trans hs.1 h.1, fun u₂ hu₂ => ?_⟩
  rcases hs.2 u₂ hu₂ with ⟨u₁, hu₁, hle⟩
  exact Nat.le_trans (h.2 u₁ hu₁) hle

theorem holds_meet {a b : CardBound} {t : Table} (ha : a.holds t) (hb : b.holds t) :
    (meet a b).holds t := by
  refine ⟨Nat.max_le.mpr ⟨ha.1, hb.1⟩, fun u hu => ?_⟩
  cases hau : a.upper <;> cases hbu : b.upper <;> simp [meet, optMin, hau, hbu] at hu
  · subst hu; exact hb.2 _ hbu
  · subst hu; exact ha.2 _ hau
  · subst hu; exact Nat.le_min.mpr ⟨ha.2 _ hau, hb.2 _ hbu⟩

theorem holds_join_left {a b : CardBound} {t : Table} (ha : a.holds t) :
    (join a b).holds t := by
  refine ⟨Nat.le_trans (Nat.min_le_left _ _) ha.1, fun u hu => ?_⟩
  cases hau : a.upper <;> cases hbu : b.upper <;> simp [join, optMax, hau, hbu] at hu
  subst hu
  exact Nat.le_trans (ha.2 _ hau) (Nat.le_max_left _ _)

theorem holds_join_right {a b : CardBound} {t : Table} (hb : b.holds t) :
    (join a b).holds t := by
  refine ⟨Nat.le_trans (Nat.min_le_right _ _) hb.1, fun u hu => ?_⟩
  cases hau : a.upper <;> cases hbu : b.upper <;> simp [join, optMax, hau, hbu] at hu
  subst hu
  exact Nat.le_trans (hb.2 _ hbu) (Nat.le_max_right _ _)

theorem eq_nil_of_isEmpty {b : CardBound} {t : Table}
    (he : b.isEmpty = true) (h : b.holds t) : t = [] := by
  have hu : b.upper = some 0 := by simpa [isEmpty] using he
  have hle : t.length ≤ 0 := h.2 0 hu
  exact List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hle)

theorem ne_nil_of_isNonEmpty {b : CardBound} {t : Table}
    (hne : b.isNonEmpty = true) (h : b.holds t) : t ≠ [] := by
  intro ht
  have hgt : 0 < b.lower := by simpa [isNonEmpty] using hne
  have hle : b.lower ≤ 0 := by simpa [ht] using h.1
  omega

theorem length_le_one_of_atMostOne {b : CardBound} {t : Table}
    (h1 : b.atMostOne = true) (h : b.holds t) : t.length ≤ 1 := by
  cases hu : b.upper with
  | none => simp [atMostOne, hu] at h1
  | some u =>
    simp [atMostOne, hu] at h1
    exact Nat.le_trans (h.2 u hu) h1

theorem length_eq_one_of_isSingleton {b : CardBound} {t : Table}
    (hs : b.isSingleton = true) (h : b.holds t) : t.length = 1 := by
  simp [isSingleton] at hs
  rcases hs with ⟨hl, hu⟩
  have hge : 1 ≤ t.length := hl ▸ h.1
  have hle : t.length ≤ 1 := h.2 1 hu
  omega

theorem length_eq_of_exact? {b : CardBound} {t : Table} {n : Nat}
    (he : b.exact? = some n) (h : b.holds t) : t.length = n := by
  cases hu : b.upper with
  | none => simp [exact?, hu] at he
  | some u =>
    simp [exact?, hu] at he
    rcases he with ⟨hl, rfl⟩
    have hge : u ≤ t.length := hl ▸ h.1
    have hle : t.length ≤ u := h.2 u hu
    omega

end CardBound

/-- Explicit certified base-table cardinality assumptions on a database. -/
abbrev TableBounds := String → CardBound

namespace TableBounds

/-- No base-table assumptions: every scan has the conservative `unknown` bound. -/
def none : TableBounds := fun _ => CardBound.unknown

/-- Database satisfaction of certified base-table cardinality assumptions. -/
def holds (tb : TableBounds) (db : DB) : Prop :=
  ∀ name, (tb name).holds (db name)

/-- Construct `TableBounds` from an association list of `(tableName, bound)` pairs. -/
def ofList (entries : List (String × CardBound)) : TableBounds :=
  fun name => (entries.find? (fun e => e.1 == name)).map Prod.snd |>.getD CardBound.unknown

/-- Single-table exact cardinality assumption. -/
def exact (name : String) (n : Nat) : TableBounds :=
  fun s => if s == name then CardBound.exact n else CardBound.unknown

/-- Single-table upper cardinality assumption. -/
def atMost (name : String) (u : Nat) : TableBounds :=
  fun s => if s == name then CardBound.atMost u else CardBound.unknown

/-- Single-table emptiness assumption. -/
def empty (name : String) : TableBounds := exact name 0

theorem holds_none (db : DB) : TableBounds.none.holds db :=
  fun _ => CardBound.holds_unknown _

theorem holds_mono {tb₁ tb₂ : TableBounds} {db : DB}
    (hle : ∀ name, (tb₁ name).subsumes (tb₂ name)) (h : tb₁.holds db) : tb₂.holds db :=
  fun name => CardBound.holds_of_subsumes (hle name) (h name)

end TableBounds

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

/-! ## Helper List Lemmas -/

private theorem length_eraseDups_loop_le {α : Type} [BEq α] :
    ∀ (as bs : List α), (List.eraseDups.loop as bs).length ≤ as.length + bs.length
  | [], bs => by simp [List.eraseDups.loop]
  | a :: as, bs => by
    simp only [List.eraseDups.loop]
    cases List.elem a bs
    · simp only
      have ih := length_eraseDups_loop_le as (a :: bs)
      simp only [List.length_cons] at ih ⊢
      omega
    · simp only
      have ih := length_eraseDups_loop_le as bs
      simp only [List.length_cons]
      omega

private theorem le_length_eraseDups_loop {α : Type} [BEq α] :
    ∀ (as bs : List α), bs.length ≤ (List.eraseDups.loop as bs).length
  | [], bs => by simp [List.eraseDups.loop]
  | a :: as, bs => by
    simp only [List.eraseDups.loop]
    cases List.elem a bs
    · simp only
      have ih := le_length_eraseDups_loop as (a :: bs)
      simp only [List.length_cons] at ih
      omega
    · simp only
      exact le_length_eraseDups_loop as bs

private theorem mem_eraseDups_loop {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (as bs : List α) (x : α), x ∈ List.eraseDups.loop as bs ↔ x ∈ as ∨ x ∈ bs
  | [], bs, x => by simp [List.eraseDups.loop]
  | a :: as, bs, x => by
    simp only [List.eraseDups.loop]
    cases h : List.elem a bs
    · simp only
      rw [mem_eraseDups_loop as (a :: bs) x]
      simp only [List.mem_cons]
      tauto
    · simp only
      rw [mem_eraseDups_loop as bs x]
      have ha : a ∈ bs := List.elem_iff.mp h
      simp only [List.mem_cons]
      constructor
      · intro hx; rcases hx with hx | hx; exact Or.inl (Or.inr hx); exact Or.inr hx
      · intro hx; rcases hx with (rfl | hx) | hx
        · exact Or.inr ha
        · exact Or.inl hx
        · exact Or.inr hx

private theorem nodup_append_singleton {α : Type} {xs : List α} {a : α}
    (hnd : xs.Nodup) (ha : a ∉ xs) : (xs ++ [a]).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    have hxa : x ≠ a := fun h => ha (h ▸ List.mem_cons_self)
    have hxs : a ∉ xs := fun h => ha (List.mem_cons_of_mem x h)
    refine List.nodup_cons.mpr ⟨?_, ih hnd.2 hxs⟩
    intro hmem
    rcases List.mem_append.mp hmem with hx | hx
    · exact hnd.1 hx
    · simp at hx; exact hxa hx

private theorem nodup_reverse_of_nodup {α : Type} : ∀ {xs : List α}, xs.Nodup → xs.reverse.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    rw [List.nodup_cons] at h
    rw [List.reverse_cons]
    exact nodup_append_singleton (nodup_reverse_of_nodup h.2) (by simpa using h.1)

private theorem nodup_eraseDups_loop {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (as bs : List α), bs.Nodup → (List.eraseDups.loop as bs).Nodup
  | [], bs, h => by simpa [List.eraseDups.loop] using nodup_reverse_of_nodup h
  | a :: as, bs, h => by
    simp only [List.eraseDups.loop]
    cases hcont : List.elem a bs
    · simp only
      apply nodup_eraseDups_loop as (a :: bs)
      refine List.nodup_cons.mpr ⟨?_, h⟩
      intro ha
      have : List.elem a bs = true := List.elem_iff.mpr ha
      rw [hcont] at this
      cases this
    · exact nodup_eraseDups_loop as bs h

private theorem length_eraseDups_le {α : Type} [BEq α] (xs : List α) :
    xs.eraseDups.length ≤ xs.length := by
  simpa [List.eraseDups] using length_eraseDups_loop_le xs []

private theorem min_one_le_length_eraseDups {α : Type} [BEq α] (xs : List α) :
    min 1 xs.length ≤ xs.eraseDups.length := by
  cases xs with
  | nil => simp [List.eraseDups, List.eraseDups.loop]
  | cons a as =>
    have h := le_length_eraseDups_loop as [a]
    simp only [List.length_singleton] at h
    have h1 : min 1 (a :: as).length = 1 := by simp
    rw [h1]
    simpa [List.eraseDups, List.eraseDups.loop] using h

private theorem mem_eraseDups_of_mem {α : Type} [BEq α] [LawfulBEq α]
    {xs : List α} {x : α} (h : x ∈ xs) : x ∈ xs.eraseDups := by
  simp only [List.eraseDups, mem_eraseDups_loop]
  exact Or.inl h

private theorem nodup_eraseDups {α : Type} [BEq α] [LawfulBEq α] (xs : List α) :
    xs.eraseDups.Nodup :=
  nodup_eraseDups_loop xs [] List.nodup_nil

private theorem length_setRows_le (all : Bool) (t : Table) : (setRows all t).length ≤ t.length := by
  cases all
  · exact length_eraseDups_le t
  · exact Nat.le_refl _

private theorem length_filterMap_le {α β : Type} (f : α → Option β) :
    ∀ (xs : List α), (xs.filterMap f).length ≤ xs.length
  | [] => Nat.le_refl 0
  | x :: xs => by
    cases h : f x <;> simp [List.filterMap, h]
    · exact Nat.le_trans (length_filterMap_le f xs) (Nat.le_succ _)
    · exact length_filterMap_le f xs

private theorem length_flatMap_le_mul {α β : Type} (f : α → List β) (k : Nat) :
    ∀ (xs : List α), (∀ x ∈ xs, (f x).length ≤ k) → (xs.flatMap f).length ≤ xs.length * k
  | [], _ => by simp
  | x :: xs, h => by
    have hx := h x (List.mem_cons_self)
    have hxs := length_flatMap_le_mul f k xs (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    omega

private theorem mul_le_length_flatMap {α β : Type} (f : α → List β) (k : Nat) :
    ∀ (xs : List α), (∀ x ∈ xs, k ≤ (f x).length) → xs.length * k ≤ (xs.flatMap f).length
  | [], _ => by simp
  | x :: xs, h => by
    have hx := h x (List.mem_cons_self)
    have hxs := mul_le_length_flatMap f k xs (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    omega

private theorem length_flatMap_eq_mul {α β : Type} (f : α → List β) (k : Nat) :
    ∀ (xs : List α), (∀ x ∈ xs, (f x).length = k) → (xs.flatMap f).length = xs.length * k
  | [], _ => by simp
  | x :: xs, h => by
    have hx := h x (List.mem_cons_self)
    have hxs := length_flatMap_eq_mul f k xs (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    omega

private theorem length_flatMap_le_of_le {α β γ : Type} (f : α → List β) (g : α → List γ) :
    ∀ (xs : List α), (∀ x ∈ xs, (f x).length ≤ (g x).length) →
      (xs.flatMap f).length ≤ (xs.flatMap g).length
  | [], _ => Nat.le_refl 0
  | x :: xs, h => by
    have hx := h x (List.mem_cons_self)
    have hxs := length_flatMap_le_of_le f g xs (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp only [List.flatMap_cons, List.length_append]
    omega

private theorem length_filter_le_of_imp {α : Type} (p q : α → Bool)
    (h : ∀ x, p x = true → q x = true) :
    ∀ (xs : List α), (xs.filter p).length ≤ (xs.filter q).length
  | [] => Nat.le_refl 0
  | x :: xs => by
    have ih := length_filter_le_of_imp p q h xs
    simp only [List.filter_cons]
    cases hp : p x
    · cases q x <;> simp <;> omega
    · have hq := h x hp
      simp [hq]
      omega

private theorem length_filter_add_not {α : Type} (p : α → Bool) :
    ∀ (xs : List α), (xs.filter p).length + (xs.filter fun x => !(p x)).length = xs.length
  | [] => rfl
  | x :: xs => by
    have ih := length_filter_add_not p xs
    cases hp : p x <;> simp [List.filter_cons, hp] <;> omega

private theorem sum_map_add {α : Type} (f g : α → Nat) :
    ∀ (xs : List α), (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum
  | [] => rfl
  | x :: xs => by
    simp [sum_map_add f g xs]
    omega

private theorem sum_indicator_nodup {α : Type} [BEq α] [LawfulBEq α] (x : α) :
    ∀ (ks : List α), ks.Nodup → x ∈ ks → (ks.map fun k => if x == k then 1 else 0).sum = 1
  | [], _, hx => nomatch hx
  | k :: ks, hnd, hx => by
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hk, hnd'⟩
    simp only [List.map_cons, List.sum_cons]
    by_cases hxk : x = k
    · subst hxk
      have hzero : (ks.map fun y => if x == y then 1 else 0).sum = 0 := by
        clear hnd' hx
        induction ks with
        | nil => rfl
        | cons y ys ih =>
          have hxy : x ≠ y := fun h => hk (h ▸ List.mem_cons_self)
          have hys : x ∉ ys := fun h => hk (List.mem_cons_of_mem y h)
          have hbeq : (x == y) = false := beq_false_of_ne hxy
          simp [hbeq, ih hys]
      simp [hzero]
    · have hx' : x ∈ ks := by
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact absurd rfl hxk
        · exact hmem
      have hbeq : (x == k) = false := beq_false_of_ne hxk
      simp [hbeq, sum_indicator_nodup x ks hnd' hx']

private theorem sum_filter_eq_length {α β : Type} [BEq β] [LawfulBEq β]
    (key : α → β) (ks : List β) (hnd : ks.Nodup) :
    ∀ (t : List α), (∀ r ∈ t, key r ∈ ks) →
      (ks.map fun k => (t.filter fun r => key r == k).length).sum = t.length
  | [], _ => by
    simp only [List.filter_nil, List.length_nil]
    induction ks with
    | nil => rfl
    | cons _ _ ih => simp [ih]
  | r :: rs, hmem => by
    have hr : key r ∈ ks := hmem r List.mem_cons_self
    have hrs : ∀ x ∈ rs, key x ∈ ks := fun x hx => hmem x (List.mem_cons_of_mem r hx)
    have hsplit : (ks.map fun k => ((r :: rs).filter fun x => key x == k).length) =
        (ks.map fun k => (if key r == k then 1 else 0) + (rs.filter fun x => key x == k).length) := by
      apply List.map_congr_left
      intro k _
      cases h : (key r == k)
      · simp [List.filter_cons, h]
      · simp [List.filter_cons, h]; omega
    rw [hsplit, sum_map_add, sum_indicator_nodup (key r) ks hnd hr,
        sum_filter_eq_length key ks hnd rs hrs]
    simp [Nat.add_comm]

theorem length_window_run (w : Window) (t : Table) : (w.run t).length = t.length := by
  unfold Window.run
  let key : Row → Row := fun r => w.partitionBy.map (Row.atCol r)
  let ks := (t.map key).eraseDups
  have hmap : (ks.flatMap fun k =>
      let rows := orderRows w.order (t.filter fun r => key r == k)
      rows.zipIdx.map fun (r, i) => r ++ w.functions.map (WindowFn.run w.order rows r i)).length =
      (ks.map fun k => (t.filter fun r => key r == k).length).sum := by
    rw [List.length_flatMap]
    congr 1
    apply List.map_congr_left
    intro k _
    simp only [List.length_map, List.length_zipIdx]
    exact (orderRows_perm w.order _).length_eq
  rw [hmap]
  apply sum_filter_eq_length key ks (nodup_eraseDups (t.map key)) t
  intro r hr
  exact mem_eraseDups_of_mem (List.mem_map.mpr ⟨r, hr, rfl⟩)

private theorem length_matchBag_le_left (keep : Bool) :
    ∀ (xs ys : Table), (matchBag keep xs ys).length ≤ xs.length
  | [], _ => Nat.le_refl 0
  | x :: xs, ys => by
    have ih := length_matchBag_le_left keep xs (ys.erase x)
    simp only [matchBag]
    split <;> simp <;> omega

private theorem length_matchBag_true_le_right :
    ∀ (xs ys : Table), (matchBag true xs ys).length ≤ ys.length
  | [], _ => Nat.zero_le _
  | x :: xs, ys => by
    simp only [matchBag]
    cases h : ys.contains x
    · simp only [h, beq_iff_eq, Bool.false_eq_true, ↓reduceIte]
      have her : ys.erase x = ys := List.erase_of_not_mem (by simpa using h)
      rw [her]
      exact length_matchBag_true_le_right xs ys
    · simp only [h, beq_self_eq_true, ↓reduceIte, List.length_cons]
      have hmem : x ∈ ys := by simpa using h
      have hlen : (ys.erase x).length = ys.length - 1 := List.length_erase_of_mem hmem
      have hpos : 0 < ys.length := List.length_pos_of_mem hmem
      have ih := length_matchBag_true_le_right xs (ys.erase x)
      omega

private theorem sub_le_length_matchBag_false :
    ∀ (xs ys : Table), xs.length - ys.length ≤ (matchBag false xs ys).length
  | [], _ => by simp
  | x :: xs, ys => by
    simp only [matchBag]
    cases h : ys.contains x
    · simp only [h, beq_self_eq_true, ↓reduceIte, List.length_cons]
      have her : ys.erase x = ys := List.erase_of_not_mem (by simpa using h)
      rw [her]
      have ih := sub_le_length_matchBag_false xs ys
      omega
    · simp only [h, beq_iff_eq, Bool.true_eq_false, ↓reduceIte]
      have hmem : x ∈ ys := by simpa using h
      have hlen : (ys.erase x).length = ys.length - 1 := List.length_erase_of_mem hmem
      have hpos : 0 < ys.length := List.length_pos_of_mem hmem
      have ih := sub_le_length_matchBag_false xs (ys.erase x)
      simp only [List.length_cons]
      omega

private theorem matchBag_false_nil : ∀ (xs : Table), matchBag false xs [] = xs
  | [] => rfl
  | x :: xs => by simp [matchBag, matchBag_false_nil xs]

private theorem length_updateRows (p : Row → Bool) (f : Row → Row) :
    ∀ (old input : Table), (updateRows p f old input).length = old.length
  | [], _ => rfl
  | r :: rs, input => by
    simp only [updateRows]
    split <;> simp [length_updateRows]

private theorem length_limitRows (fetch : Option Nat) (t : Table) :
    (limitRows fetch t).length = fetch.elim t.length (min · t.length) := by
  cases fetch <;> simp [limitRows, Option.elim, List.length_take]

private theorem length_extend_none (a : Row) (hits : Table) :
    (extend a none hits).length = hits.length := by
  simp [extend]

private theorem length_extend_some (a : Row) (w : Nat) (hits : Table) :
    (extend a (some w) hits).length = max 1 hits.length := by
  cases hits <;> simp [extend]

private theorem right_join_lower_bound (f : Row → Row → Bool) (l : Table) :
    ∀ (r : Table),
      r.length ≤ (l.flatMap fun a => r.filter (f a)).length +
        (r.filter fun b => !(l.any fun a => f a b)).length
  | [] => by simp
  | b :: rs => by
    have ih := right_join_lower_bound f l rs
    have hsplit : (l.flatMap fun a => (b :: rs).filter (f a)).length =
        (l.filter fun a => f a b).length + (l.flatMap fun a => rs.filter (f a)).length := by
      clear ih
      induction l with
      | nil => simp
      | cons a as ihl =>
        rw [List.flatMap_cons, List.length_append, List.flatMap_cons, List.length_append, ihl]
        rw [List.filter_cons, List.filter_cons]
        cases hfab : f a b
        · simp only [Bool.false_eq_true, ↓reduceIte]; omega
        · simp only [↓reduceIte, List.length_cons]; omega
    rw [hsplit]
    simp only [List.filter_cons, List.length_cons]
    cases hany : l.any (fun a => f a b)
    · simp only [hany, Bool.not_false, ↓reduceIte, List.length_cons]
      omega
    · rcases List.any_eq_true.mp hany with ⟨a, ha, hfab⟩
      have hpos : 0 < (l.filter fun a => f a b).length :=
        List.length_pos_of_mem (List.mem_filter.mpr ⟨ha, hfab⟩)
      simp only [hany, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      omega

private theorem right_join_upper_bound (f : Row → Row → Bool) (l r : Table) :
    (l.flatMap fun a => r.filter (f a)).length +
      (r.filter fun b => !(l.any fun a => f a b)).length ≤
      max r.length (l.length * r.length) := by
  let matched := r.filter fun b => l.any fun a => f a b
  let unmatched := r.filter fun b => !(l.any fun a => f a b)
  have hsum : matched.length + unmatched.length = r.length := length_filter_add_not _ r
  have hleft : (l.flatMap fun a => r.filter (f a)).length ≤ l.length * matched.length := by
    apply length_flatMap_le_mul _ matched.length l
    intro a ha
    exact length_filter_le_of_imp (f a) (fun b => l.any fun a' => f a' b)
      (fun b hfab => List.any_eq_true.mpr ⟨a, ha, hfab⟩) r
  change (l.flatMap fun a => r.filter (f a)).length + unmatched.length ≤
      max r.length (l.length * r.length)
  cases hl : l.length with
  | zero =>
    rw [hl, Nat.zero_mul] at hleft
    have : unmatched.length ≤ r.length := by omega
    exact Nat.le_trans (by omega) (Nat.le_max_left _ _)
  | succ k =>
    have hmul : l.length * matched.length + unmatched.length ≤ l.length * r.length := by
      rw [← hsum, Nat.mul_add]
      have : unmatched.length ≤ (k + 1) * unmatched.length := by
        rw [Nat.succ_mul]; omega
      rw [hl]
      omega
    have hres : (l.flatMap fun a => r.filter (f a)).length + unmatched.length ≤
        l.length * r.length := Nat.le_trans (Nat.add_le_add_right hleft _) hmul
    rw [← hl]
    exact Nat.le_trans hres (Nat.le_max_right _ _)

private theorem full_join_upper_bound (f : Row → Row → Bool) (v : Nat) (l r : Table) :
    (l.flatMap fun a => extend a (some v) (r.filter (f a))).length +
      (r.filter fun b => !(l.any fun a => f a b)).length ≤
      max (l.length + r.length) (l.length * r.length) := by
  let matched := r.filter fun b => l.any fun a => f a b
  let unmatched := r.filter fun b => !(l.any fun a => f a b)
  have hsum : matched.length + unmatched.length = r.length := length_filter_add_not _ r
  change (l.flatMap fun a => extend a (some v) (r.filter (f a))).length + unmatched.length ≤
      max (l.length + r.length) (l.length * r.length)
  cases hm : matched.length with
  | zero =>
    have hleft : (l.flatMap fun a => extend a (some v) (r.filter (f a))).length ≤ l.length := by
      have h := length_flatMap_le_mul (fun a => extend a (some v) (r.filter (f a))) 1 l (by
        intro a ha
        rw [length_extend_some]
        have hle := length_filter_le_of_imp (f a) (fun b => l.any fun a' => f a' b)
          (fun b hfab => List.any_eq_true.mpr ⟨a, ha, hfab⟩) r
        change (r.filter (f a)).length ≤ matched.length at hle
        omega)
      simpa using h
    have hu : unmatched.length ≤ r.length := by omega
    exact Nat.le_trans (Nat.add_le_add hleft hu) (Nat.le_max_left _ _)
  | succ m =>
    have hleft : (l.flatMap fun a => extend a (some v) (r.filter (f a))).length ≤
        l.length * matched.length := by
      apply length_flatMap_le_mul _ matched.length l
      intro a ha
      rw [length_extend_some]
      have hle := length_filter_le_of_imp (f a) (fun b => l.any fun a' => f a' b)
        (fun b hfab => List.any_eq_true.mpr ⟨a, ha, hfab⟩) r
      change (r.filter (f a)).length ≤ matched.length at hle
      omega
    cases hl : l.length with
    | zero =>
      rw [hl, Nat.zero_mul] at hleft
      have : unmatched.length ≤ l.length + r.length := by omega
      rw [← hl]
      exact Nat.le_trans (by omega) (Nat.le_max_left _ _)
    | succ k =>
      have hmul : l.length * matched.length + unmatched.length ≤ l.length * r.length := by
        rw [← hsum, Nat.mul_add]
        have : unmatched.length ≤ (k + 1) * unmatched.length := by
          rw [Nat.succ_mul]; omega
        rw [hl]
        omega
      have hres : (l.flatMap fun a => extend a (some v) (r.filter (f a))).length + unmatched.length ≤
          l.length * r.length := Nat.le_trans (Nat.add_le_add_right hleft _) hmul
      rw [← hl]
      exact Nat.le_trans hres (Nat.le_max_right _ _)

/-! ## Option Arithmetic Lemmas -/

private theorem optAdd_sound {a b : Option Nat} {x y u : Nat}
    (hx : ∀ ua, a = some ua → x ≤ ua) (hy : ∀ ub, b = some ub → y ≤ ub)
    (hu : CardBound.optAdd a b = some u) : x + y ≤ u := by
  cases a <;> cases b <;> simp [CardBound.optAdd] at hu
  subst hu
  exact Nat.add_le_add (hx _ rfl) (hy _ rfl)

private theorem optMul_sound {a b : Option Nat} {x y u : Nat}
    (hx : ∀ ua, a = some ua → x ≤ ua) (hy : ∀ ub, b = some ub → y ≤ ub)
    (hu : CardBound.optMul a b = some u) : x * y ≤ u := by
  cases a with
  | none =>
    cases b with
    | none => simp [CardBound.optMul] at hu
    | some ub =>
      cases ub with
      | zero =>
        simp [CardBound.optMul] at hu
        subst hu
        have : y = 0 := Nat.le_zero.mp (hy 0 rfl)
        simp [this]
      | succ _ => simp [CardBound.optMul] at hu
  | some ua =>
    cases ua with
    | zero =>
      simp [CardBound.optMul] at hu
      subst hu
      have : x = 0 := Nat.le_zero.mp (hx 0 rfl)
      simp [this]
    | succ ua' =>
      cases b with
      | none => simp [CardBound.optMul] at hu
      | some ub =>
        cases ub with
        | zero =>
          simp [CardBound.optMul] at hu
          subst hu
          have : y = 0 := Nat.le_zero.mp (hy 0 rfl)
          simp [this]
        | succ ub' =>
          simp [CardBound.optMul] at hu
          subst hu
          exact Nat.mul_le_mul (hx _ rfl) (hy _ rfl)

private theorem optMin_sound {a b : Option Nat} {x y z u : Nat}
    (hzx : z ≤ x) (hzy : z ≤ y)
    (hx : ∀ ua, a = some ua → x ≤ ua) (hy : ∀ ub, b = some ub → y ≤ ub)
    (hu : CardBound.optMin a b = some u) : z ≤ u := by
  cases a <;> cases b <;> simp [CardBound.optMin] at hu
  · subst hu; exact Nat.le_trans hzy (hy _ rfl)
  · subst hu; exact Nat.le_trans hzx (hx _ rfl)
  · subst hu; exact Nat.le_min.mpr ⟨Nat.le_trans hzx (hx _ rfl), Nat.le_trans hzy (hy _ rfl)⟩

private theorem optMax_sound {a b : Option Nat} {x y u : Nat}
    (hx : ∀ ua, a = some ua → x ≤ ua) (hy : ∀ ub, b = some ub → y ≤ ub)
    (hu : CardBound.optMax a b = some u) : max x y ≤ u := by
  cases a <;> cases b <;> simp [CardBound.optMax] at hu
  subst hu
  exact Nat.max_le.mpr ⟨Nat.le_trans (hx _ rfl) (Nat.le_max_left _ _),
                        Nat.le_trans (hy _ rfl) (Nat.le_max_right _ _)⟩

/-! ## RepeatUnion Upper-Bound Recurrence -/

/-- Exact worst-case upper bound recurrence for `iterateRows` over `n` rounds. -/
def repeatUpper (acc delta r : Nat) : Nat → Nat
  | 0 => acc
  | n + 1 =>
    if delta == 0 then acc
    else
      let next := delta * r
      repeatUpper (acc + next) next r n

private theorem le_repeatUpper (acc delta r : Nat) :
    ∀ n, acc ≤ repeatUpper acc delta r n
  | 0 => Nat.le_refl _
  | n + 1 => by
    simp only [repeatUpper]
    split
    · exact Nat.le_refl _
    · exact Nat.le_trans (Nat.le_add_right acc _) (le_repeatUpper _ _ _ n)

private theorem repeatUpper_mono {r : Nat} :
    ∀ (n acc₁ acc₂ delta₁ delta₂ : Nat),
      acc₁ ≤ acc₂ → delta₁ ≤ delta₂ →
      repeatUpper acc₁ delta₁ r n ≤ repeatUpper acc₂ delta₂ r n
  | 0, _, _, _, _, hacc, _ => hacc
  | n + 1, acc₁, acc₂, delta₁, delta₂, hacc, hdelta => by
    simp only [repeatUpper]
    cases hd1 : (delta₁ == 0)
    · have hd2 : (delta₂ == 0) = false := by
        cases hd2' : (delta₂ == 0)
        · rfl
        · have : delta₂ = 0 := by simpa using hd2'
          have : delta₁ = 0 := by omega
          simp [this] at hd1
      simp only [hd2, Bool.false_eq_true, ↓reduceIte]
      have hmul : delta₁ * r ≤ delta₂ * r := Nat.mul_le_mul_right r hdelta
      exact repeatUpper_mono n _ _ _ _ (Nat.add_le_add hacc hmul) hmul
    · simp only [↓reduceIte]
      cases hd2 : (delta₂ == 0)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact Nat.le_trans hacc (Nat.le_trans (Nat.le_add_right acc₂ _) (le_repeatUpper _ _ _ n))
      · simpa using hacc

private theorem repeatUpper_zero_r (acc delta : Nat) :
    ∀ n, repeatUpper acc delta 0 n = acc
  | 0 => rfl
  | n + 1 => by
    simp only [repeatUpper, Nat.mul_zero, Nat.add_zero]
    split
    · rfl
    · cases n <;> simp [repeatUpper]

private theorem le_length_iterateRows_go (all : Bool) (advance : Table → Table) :
    ∀ (n : Nat) (acc delta : Table), acc.length ≤ (iterateRows.go all advance acc delta n).length
  | 0, acc, _ => Nat.le_refl _
  | n + 1, acc, delta => by
    simp only [iterateRows.go]
    split
    · exact Nat.le_refl _
    · exact Nat.le_trans (by simp) (le_length_iterateRows_go all advance n (acc ++ _) _)

private theorem length_iterateRows_go_le (all : Bool) (advance : Table → Table) (r : Nat)
    (hadv : ∀ d, (advance d).length ≤ d.length * r) :
    ∀ (n : Nat) (acc delta : Table),
      (iterateRows.go all advance acc delta n).length ≤
        repeatUpper acc.length delta.length r n
  | 0, _, _ => Nat.le_refl _
  | n + 1, acc, delta => by
    simp only [iterateRows.go, repeatUpper]
    cases hd : delta.isEmpty
    · have hlen0 : (delta.length == 0) = false := by
        cases delta with
        | nil => simp at hd
        | cons _ _ => rfl
      simp only [Bool.false_eq_true, ↓reduceIte, hlen0]
      let next := advance delta
      let fresh := if all then next else next.eraseDups.filter (!acc.contains ·)
      have hfresh : fresh.length ≤ delta.length * r := by
        have h1 : fresh.length ≤ next.length := by
          cases all
          · exact Nat.le_trans (List.length_filter_le _ _) (length_eraseDups_le _)
          · exact Nat.le_refl _
        exact Nat.le_trans h1 (hadv delta)
      have ih := length_iterateRows_go_le all advance r hadv n (acc ++ fresh) fresh
      rw [List.length_append] at ih
      have hmono := repeatUpper_mono (r := r) n (acc.length + fresh.length)
        (acc.length + delta.length * r) fresh.length (delta.length * r)
        (Nat.add_le_add_left hfresh _) hfresh
      exact Nat.le_trans ih hmono
    · have hlen0 : (delta.length == 0) = true := by
        cases delta with
        | nil => rfl
        | cons _ _ => simp at hd
      simp [hlen0]

namespace DAG

/-! ## Per-Operator Certified Cardinality Transfers -/

/-- Certified cardinality transfer for `filter` and `calc`. -/
def filterCardBound (p : Pred) (b : CardBound) : CardBound :=
  let st := p.staticStatus
  if st.isTrue then b
  else if st.isUnsat then CardBound.exact 0
  else { lower := 0, upper := b.upper }

/-- Certified cardinality transfer for `sort` (including `OFFSET` and `LIMIT`/`FETCH`). -/
def sortCardBound (offset : Nat) (fetch : Option Nat) (b : CardBound) : CardBound :=
  let lo := b.lower - offset
  let hi := b.upper.map (· - offset)
  match fetch with
  | none => { lower := lo, upper := hi }
  | some n =>
    { lower := min n lo
      upper := some (hi.elim n (min n)) }

/-- Certified cardinality transfer for `union`. -/
def unionCardBound (all : Bool) (l r : CardBound) : CardBound :=
  { lower := if all then l.lower + r.lower else min 1 (l.lower + r.lower)
    upper := CardBound.optAdd l.upper r.upper }

/-- Certified cardinality transfer for `intersect`. -/
def intersectCardBound (_all : Bool) (l r : CardBound) : CardBound :=
  { lower := 0, upper := CardBound.optMin l.upper r.upper }

/-- Certified cardinality transfer for `minus`. -/
def minusCardBound (all : Bool) (l r : CardBound) : CardBound :=
  let lo :=
    if all then
      match r.upper with
      | some u => l.lower - u
      | none => 0
    else
      if r.upper == some 0 then min 1 l.lower else 0
  { lower := lo, upper := l.upper }

/-- Certified cardinality transfer for `aggregate` (including `GROUPING SETS` and global aggregates). -/
def aggregateCardBound (spec : Grouping) (b : CardBound) : CardBound :=
  let sets := spec.sets.getD [List.range spec.keys.length]
  sets.foldl (fun acc indices =>
    let part :=
      if indices.isEmpty then CardBound.exact 1
      else { lower := min 1 b.lower, upper := b.upper }
    CardBound.add acc part) (CardBound.exact 0)

/-- Right-side cap applied by optional `fetch` in `correlate` / `join`. -/
private def capNat (fetch : Option Nat) (n : Nat) : Nat :=
  fetch.elim n (min · n)

private def capOpt (fetch : Option Nat) (u : Option Nat) : Option Nat :=
  match fetch with
  | none => u
  | some f => some (u.elim f (min f))

/-- Certified cardinality transfer for `join` and `correlate`. -/
def joinCardBound (k : JoinKind) (p : Pred) (fetch : Option Nat)
    (l r : CardBound) : CardBound :=
  let st := p.staticStatus
  let rCapLo := capNat fetch r.lower
  let rCapHi := capOpt fetch r.upper
  match k with
  | .inner =>
    if st.isUnsat then CardBound.exact 0
    else if st.isTrue then
      { lower := l.lower * rCapLo, upper := CardBound.optMul l.upper rCapHi }
    else
      { lower := 0, upper := CardBound.optMul l.upper rCapHi }
  | .semi =>
    if st.isUnsat || fetch == some 0 || r.upper == some 0 then CardBound.exact 0
    else if st.isTrue && r.lower > 0 then l
    else { lower := 0, upper := l.upper }
  | .anti =>
    if st.isUnsat || fetch == some 0 || r.upper == some 0 then l
    else if st.isTrue && r.lower > 0 then CardBound.exact 0
    else { lower := 0, upper := l.upper }
  | .left _ =>
    if st.isUnsat || fetch == some 0 || r.upper == some 0 then l
    else if st.isTrue then
      { lower := l.lower * max 1 rCapLo
        upper := CardBound.optMul l.upper (rCapHi.map (max 1)) }
    else
      { lower := l.lower
        upper := CardBound.optMul l.upper (rCapHi.map (max 1)) }
  | .right _ =>
    if st.isUnsat || l.upper == some 0 then r
    else if st.isTrue && l.lower > 0 then
      { lower := l.lower * rCapLo, upper := CardBound.optMul l.upper rCapHi }
    else match fetch with
      | none =>
        { lower := r.lower
          upper := CardBound.optMax r.upper (CardBound.optMul l.upper r.upper) }
      | some _ =>
        { lower := 0
          upper := CardBound.optAdd (CardBound.optMul l.upper rCapHi) r.upper }
  | .full _ _ =>
    if st.isUnsat then CardBound.add l r
    else if l.upper == some 0 then r
    else if r.upper == some 0 then l
    else if st.isTrue && l.lower > 0 then
      { lower := l.lower * max 1 rCapLo
        upper := CardBound.optMul l.upper (rCapHi.map (max 1)) }
    else match fetch with
      | none =>
        { lower := max l.lower r.lower
          upper := CardBound.optMax (CardBound.optAdd l.upper r.upper)
            (CardBound.optMul l.upper r.upper) }
      | some _ =>
        { lower := l.lower
          upper := CardBound.optAdd (CardBound.optMul l.upper (rCapHi.map (max 1))) r.upper }

/-- Certified cardinality transfer for `asofJoin`. -/
def asofCardBound (spec : AsOf) (l r : CardBound) : CardBound :=
  if spec.rightWidth.isSome then l
  else if r.upper == some 0 || spec.condition.staticStatus.isUnsat then CardBound.exact 0
  else { lower := 0, upper := l.upper }

/-- Certified cardinality transfer for `repeatUnion` (conservative fallback on unbounded links). -/
def repeatUnionCardBound (spec : Iteration) (l r : CardBound) : CardBound :=
  let lo := if spec.all then l.lower else min 1 l.lower
  let hi :=
    if l.upper == some 0 then some 0
    else if spec.limit == 0 || r.upper == some 0 || spec.condition.staticStatus.isUnsat then l.upper
    else match l.upper, r.upper with
      | some s, some rk => some (repeatUpper s s rk spec.limit)
      | _, _ => none
  { lower := lo, upper := hi }

/-- Certified cardinality transfer for `tableModify`. -/
def tableModifyCardBound (op : Modification) (old input : CardBound) : CardBound :=
  match op with
  | .insert => CardBound.add old input
  | .delete => minusCardBound true old input
  | .update _ _ => old

/-- Complete certified cardinality transfer function for all `Node` constructors. -/
def Node.cardBound (tb : TableBounds) : Transfer CardBound := fun get n =>
  match n with
  | .scan name => tb name
  | .values _ rows => CardBound.exact rows.length
  | .tableFunctionScan fn => CardBound.exact fn.size
  | .filter p i => filterCardBound p (get i)
  | .project _ i => get i
  | .calc p _ i => filterCardBound p (get i)
  | .join k p i j => joinCardBound k p none (get i) (get j)
  | .correlate k p fetch i j => joinCardBound k p fetch (get i) (get j)
  | .aggregate spec i => aggregateCardBound spec (get i)
  | .sort _ off fetch i => sortCardBound off fetch (get i)
  | .window _ i => get i
  | .union all i j => unionCardBound all (get i) (get j)
  | .intersect all i j => intersectCardBound all (get i) (get j)
  | .minus all i j => minusCardBound all (get i) (get j)
  | .exchange _ i | .sortExchange _ _ i | .tableSpool i => get i
  | .uncollect _ _ i =>
    if (get i).upper == some 0 then CardBound.exact 0 else CardBound.unknown
  | .snapshot _ _ _ i => { lower := 0, upper := (get i).upper }
  | .repeatUnion spec i j => repeatUnionCardBound spec (get i) (get j)
  | .matchRows _ _ => CardBound.unknown
  | .asofJoin spec i j => asofCardBound spec (get i) (get j)
  | .tableModify name op i => tableModifyCardBound op (tb name) (get i)

/-! ## Per-Operator Soundness Proofs -/

theorem filterCardBound_sound (p : Pred) {b : CardBound} {t : Table} (hb : b.holds t) :
    (filterCardBound p b).holds (t.filter (test p)) := by
  unfold filterCardBound
  by_cases ht : p.staticStatus.isTrue = true
  · simp only [ht, ↓reduceIte]
    have hfilt : t.filter (test p) = t :=
      List.filter_eq_self.mpr (fun r _ => Pred.test_of_alwaysTrue ht r)
    rw [hfilt]; exact hb
  · simp only [ht, Bool.false_eq_true, ↓reduceIte]
    by_cases hu : p.staticStatus.isUnsat = true
    · simp only [hu, ↓reduceIte]
      have hfilt : t.filter (test p) = [] :=
        List.filter_eq_nil_iff.mpr (fun r _ => by simp [Pred.test_of_alwaysUnsat hu r])
      rw [hfilt]; exact CardBound.holds_exact []
    · simp only [hu, Bool.false_eq_true, ↓reduceIte]
      exact ⟨Nat.zero_le _, fun u hbu => Nat.le_trans (List.length_filter_le _ _) (hb.2 u hbu)⟩

theorem sortCardBound_sound (keys : List SortKey) (offset : Nat) (fetch : Option Nat)
    {b : CardBound} {t : Table} (hb : b.holds t) :
    (sortCardBound offset fetch b).holds (limitRows fetch ((orderRows keys t).drop offset)) := by
  have hord : (orderRows keys t).length = t.length := (orderRows_perm keys t).length_eq
  have hdrop : ((orderRows keys t).drop offset).length = t.length - offset := by
    rw [List.length_drop, hord]
  cases fetch with
  | none =>
    simp only [sortCardBound, limitRows]
    refine ⟨?_, fun u hu => ?_⟩
    · rw [hdrop]; exact Nat.sub_le_sub_right hb.1 offset
    · cases hbu : b.upper with
      | none => simp [hbu] at hu
      | some ub =>
        simp [hbu] at hu; subst hu
        rw [hdrop]; exact Nat.sub_le_sub_right (hb.2 ub hbu) offset
  | some n =>
    simp only [sortCardBound, limitRows, CardBound.holds, List.length_take, hdrop]
    refine ⟨?_, fun u hu => ?_⟩
    · exact Nat.le_min.mpr ⟨Nat.min_le_left _ _,
        Nat.le_trans (Nat.min_le_right _ _) (Nat.sub_le_sub_right hb.1 offset)⟩
    · cases hbu : b.upper with
      | none =>
        simp [hbu, Option.elim] at hu; subst hu
        exact Nat.min_le_left _ _
      | some ub =>
        simp [hbu, Option.elim] at hu; subst hu
        exact Nat.le_min.mpr ⟨Nat.min_le_left _ _,
          Nat.le_trans (Nat.min_le_right _ _) (Nat.sub_le_sub_right (hb.2 ub hbu) offset)⟩

theorem unionCardBound_sound (all : Bool) {bl br : CardBound} {l r : Table}
    (hl : bl.holds l) (hr : br.holds r) :
    (unionCardBound all bl br).holds (setRows all (l ++ r)) := by
  cases all
  · refine ⟨?_, fun u hu => ?_⟩
    · simp only [unionCardBound, Bool.false_eq_true, ↓reduceIte, setRows]
      have h1 := min_one_le_length_eraseDups (l ++ r)
      have h2 : min 1 (bl.lower + br.lower) ≤ min 1 (l ++ r).length := by
        rw [List.length_append]
        exact Nat.le_min.mpr ⟨Nat.min_le_left _ _,
          Nat.le_trans (Nat.min_le_right _ _) (Nat.add_le_add hl.1 hr.1)⟩
      exact Nat.le_trans h2 h1
    · have hle : (setRows false (l ++ r)).length ≤ l.length + r.length := by
        simpa [List.length_append] using length_setRows_le false (l ++ r)
      exact Nat.le_trans hle (optAdd_sound hl.2 hr.2 hu)
  · refine ⟨?_, fun u hu => ?_⟩
    · simp only [unionCardBound, ↓reduceIte, setRows, List.length_append]
      exact Nat.add_le_add hl.1 hr.1
    · simp only [setRows, ↓reduceIte, List.length_append]
      exact optAdd_sound hl.2 hr.2 hu

theorem intersectCardBound_sound (all : Bool) {bl br : CardBound} {l r : Table}
    (hl : bl.holds l) (hr : br.holds r) :
    (intersectCardBound all bl br).holds (matchBag true (setRows all l) r) := by
  refine ⟨Nat.zero_le _, fun u hu => ?_⟩
  have h1 : (matchBag true (setRows all l) r).length ≤ l.length :=
    Nat.le_trans (length_matchBag_le_left true _ _) (length_setRows_le all l)
  have h2 : (matchBag true (setRows all l) r).length ≤ r.length :=
    length_matchBag_true_le_right _ _
  exact optMin_sound h1 h2 hl.2 hr.2 hu

theorem minusCardBound_sound (all : Bool) {bl br : CardBound} {l r : Table}
    (hl : bl.holds l) (hr : br.holds r) :
    (minusCardBound all bl br).holds (matchBag false (setRows all l) r) := by
  refine ⟨?_, fun u hu => ?_⟩
  · cases all
    · simp only [minusCardBound, Bool.false_eq_true, ↓reduceIte, setRows]
      split
      · rename_i hr0
        have hru : br.upper = some 0 := by simpa using hr0
        have hrnil : r = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (hr.2 0 hru))
        rw [hrnil, matchBag_false_nil]
        have h1 := min_one_le_length_eraseDups l
        exact Nat.le_trans (Nat.le_min.mpr ⟨Nat.min_le_left _ _,
          Nat.le_trans (Nat.min_le_right _ _) hl.1⟩) h1
      · exact Nat.zero_le _
    · simp only [minusCardBound, ↓reduceIte, setRows]
      cases hru : br.upper with
      | none => exact Nat.zero_le _
      | some ur =>
        simp only [hru]
        have hsub := sub_le_length_matchBag_false l r
        have hlle := hl.1
        have hrle := hr.2 ur hru
        omega
  · have h1 : (matchBag false (setRows all l) r).length ≤ l.length :=
      Nat.le_trans (length_matchBag_le_left false _ _) (length_setRows_le all l)
    exact Nat.le_trans h1 (hl.2 u hu)

private theorem aggregate_fold_sound (spec : Grouping) (b : CardBound) (t : Table)
    (hb : b.holds t) (sets : List (List Nat)) :
    ∀ (acc : CardBound) (prefixRows : Table),
      acc.holds prefixRows →
      (sets.foldl (fun acc indices =>
        let part := if indices.isEmpty then CardBound.exact 1
                    else { lower := min 1 b.lower, upper := b.upper }
        CardBound.add acc part) acc).holds
      (prefixRows ++ sets.flatMap fun indices =>
        let key := fun r => (project spec.keys r).zipIdx.map fun (x, i) =>
          if indices.contains i then x else Cell.null
        let groups := if indices.isEmpty then [List.replicate spec.keys.length Cell.null]
                      else (t.map key).eraseDups
        groups.map fun k =>
          let group := t.filter fun r => key r == k
          k ++ spec.calls.map (fun a => a.run group)) := by
  induction sets with
  | nil =>
    intro acc prefixRows hacc
    simpa using hacc
  | cons indices rest ih =>
    intro acc prefixRows hacc
    simp only [List.foldl_cons, List.flatMap_cons]
    have hassoc : prefixRows ++ (
        (if indices.isEmpty then [List.replicate spec.keys.length Cell.null]
         else (t.map (fun r => (project spec.keys r).zipIdx.map fun (x, i) =>
           if indices.contains i then x else Cell.null)).eraseDups).map (fun k =>
             let group := t.filter fun r =>
               ((project spec.keys r).zipIdx.map fun (x, i) =>
                 if indices.contains i then x else Cell.null) == k
             k ++ spec.calls.map (fun a => a.run group)) ++
        rest.flatMap fun indices =>
          let key := fun r => (project spec.keys r).zipIdx.map fun (x, i) =>
            if indices.contains i then x else Cell.null
          let groups := if indices.isEmpty then [List.replicate spec.keys.length Cell.null]
                        else (t.map key).eraseDups
          groups.map fun k =>
            let group := t.filter fun r => key r == k
            k ++ spec.calls.map (fun a => a.run group)) =
      (prefixRows ++ (if indices.isEmpty then [List.replicate spec.keys.length Cell.null]
         else (t.map (fun r => (project spec.keys r).zipIdx.map fun (x, i) =>
           if indices.contains i then x else Cell.null)).eraseDups).map (fun k =>
             let group := t.filter fun r =>
               ((project spec.keys r).zipIdx.map fun (x, i) =>
                 if indices.contains i then x else Cell.null) == k
             k ++ spec.calls.map (fun a => a.run group))) ++
      rest.flatMap fun indices =>
        let key := fun r => (project spec.keys r).zipIdx.map fun (x, i) =>
          if indices.contains i then x else Cell.null
        let groups := if indices.isEmpty then [List.replicate spec.keys.length Cell.null]
                      else (t.map key).eraseDups
        groups.map fun k =>
          let group := t.filter fun r => key r == k
          k ++ spec.calls.map (fun a => a.run group) := by
      rw [List.append_assoc]
    rw [hassoc]
    apply ih
    have hpart : (if indices.isEmpty then CardBound.exact 1
                  else { lower := min 1 b.lower, upper := b.upper }).holds
        ((if indices.isEmpty then [List.replicate spec.keys.length Cell.null]
          else (t.map (fun r => (project spec.keys r).zipIdx.map fun (x, i) =>
            if indices.contains i then x else Cell.null)).eraseDups).map (fun k =>
              let group := t.filter fun r =>
                ((project spec.keys r).zipIdx.map fun (x, i) =>
                  if indices.contains i then x else Cell.null) == k
              k ++ spec.calls.map (fun a => a.run group))) := by
      cases hi : indices.isEmpty
      · simp only [Bool.false_eq_true, ↓reduceIte, CardBound.holds, List.length_map]
        refine ⟨?_, fun u hu => ?_⟩
        · have h1 := min_one_le_length_eraseDups (t.map fun r =>
            (project spec.keys r).zipIdx.map fun (x, i) =>
              if indices.contains i then x else Cell.null)
          rw [List.length_map] at h1
          exact Nat.le_trans (Nat.le_min.mpr ⟨Nat.min_le_left _ _,
            Nat.le_trans (Nat.min_le_right _ _) hb.1⟩) h1
        · have hle := length_eraseDups_le (t.map fun r =>
            (project spec.keys r).zipIdx.map fun (x, i) =>
              if indices.contains i then x else Cell.null)
          rw [List.length_map] at hle
          exact Nat.le_trans hle (hb.2 u hu)
      · simp only [↓reduceIte, CardBound.holds, CardBound.exact, List.length_map, List.length_singleton]
        exact ⟨Nat.le_refl 1, fun u hu => by cases hu; exact Nat.le_refl 1⟩
    refine ⟨?_, fun u hu => ?_⟩
    · simp only [CardBound.add, List.length_append]
      exact Nat.add_le_add hacc.1 hpart.1
    · simp only [List.length_append]
      exact optAdd_sound hacc.2 hpart.2 hu

theorem aggregateCardBound_sound (spec : Grouping) {b : CardBound} {t : Table} (hb : b.holds t) :
    (aggregateCardBound spec b).holds (spec.run t) := by
  unfold aggregateCardBound Grouping.run
  have h := aggregate_fold_sound spec b t hb (spec.sets.getD [List.range spec.keys.length])
    (CardBound.exact 0) [] (CardBound.holds_exact [])
  simpa using h

private theorem capOpt_sound {fetch : Option Nat} {r : CardBound} {rt : Table}
    (hr : r.holds rt) :
    ∀ u, capOpt fetch r.upper = some u → capNat fetch rt.length ≤ u := by
  intro u hu
  cases fetch with
  | none =>
    simp only [capOpt, capNat, Option.elim] at hu ⊢
    exact hr.2 u hu
  | some f =>
    simp only [capOpt, capNat, Option.elim] at hu ⊢
    cases hru : r.upper with
    | none =>
      simp only [hru, Option.elim, Option.some.injEq] at hu; subst hu
      exact Nat.min_le_left _ _
    | some ru =>
      simp only [hru, Option.elim, Option.some.injEq] at hu; subst hu
      exact Nat.le_min.mpr ⟨Nat.min_le_left _ _, Nat.le_trans (Nat.min_le_right _ _) (hr.2 ru hru)⟩

private theorem capNat_mono (fetch : Option Nat) {a b : Nat} (h : a ≤ b) :
    capNat fetch a ≤ capNat fetch b := by
  cases fetch with
  | none => exact h
  | some f =>
    simp only [capNat, Option.elim]
    exact Nat.le_min.mpr ⟨Nat.min_le_left _ _, Nat.le_trans (Nat.min_le_right _ _) h⟩

private theorem hits_length_le (p : Pred) (fetch : Option Nat) (a : Row) (r : Table) :
    (limitRows fetch (r.filter fun b => test p (a ++ b))).length ≤ capNat fetch r.length := by
  rw [length_limitRows]
  cases fetch with
  | none => exact List.length_filter_le _ _
  | some f =>
    simp only [capNat, Option.elim]
    exact Nat.le_min.mpr ⟨Nat.min_le_left _ _,
      Nat.le_trans (Nat.min_le_right _ _) (List.length_filter_le _ _)⟩

private theorem hits_eq_nil_of_unsat {p : Pred} (hu : p.staticStatus.isUnsat = true)
    (fetch : Option Nat) (a : Row) (r : Table) :
    limitRows fetch (r.filter fun b => test p (a ++ b)) = [] := by
  have hf : r.filter (fun b => test p (a ++ b)) = [] :=
    List.filter_eq_nil_iff.mpr (fun b _ => by simp [Pred.test_of_alwaysUnsat hu (a ++ b)])
  rw [hf]
  cases fetch <;> simp [limitRows]

private theorem hits_length_of_true {p : Pred} (ht : p.staticStatus.isTrue = true)
    (fetch : Option Nat) (a : Row) (r : Table) :
    (limitRows fetch (r.filter fun b => test p (a ++ b))).length = capNat fetch r.length := by
  have hf : r.filter (fun b => test p (a ++ b)) = r :=
    List.filter_eq_self.mpr (fun b _ => Pred.test_of_alwaysTrue ht (a ++ b))
  rw [hf, length_limitRows]
  rfl

private theorem inner_join_length_le (p : Pred) (fetch : Option Nat) (l r : Table) :
    (joinRows .inner p l r fetch).length ≤ l.length * capNat fetch r.length := by
  cases fetch with
  | none =>
    simp only [joinRows, capNat, Option.elim]
    have h1 := List.length_filter_le (test p) (l.flatMap fun a => r.map (a ++ ·))
    have h2 : (l.flatMap fun a => r.map (a ++ ·)).length = l.length * r.length :=
      length_flatMap_eq_mul _ r.length l (fun _ _ => List.length_map ..)
    omega
  | some f =>
    simp only [joinRows]
    apply length_flatMap_le_mul _ (capNat (some f) r.length) l
    intro a _
    rw [length_extend_none]
    exact hits_length_le p (some f) a r

private theorem inner_join_length_of_true {p : Pred} (ht : p.staticStatus.isTrue = true)
    (fetch : Option Nat) (l r : Table) :
    (joinRows .inner p l r fetch).length = l.length * capNat fetch r.length := by
  cases fetch with
  | none =>
    simp only [joinRows, capNat, Option.elim]
    have hf : (l.flatMap fun a => r.map (a ++ ·)).filter (test p) =
        l.flatMap fun a => r.map (a ++ ·) :=
      List.filter_eq_self.mpr (fun row _ => Pred.test_of_alwaysTrue ht row)
    rw [hf]
    exact length_flatMap_eq_mul _ r.length l (fun _ _ => List.length_map ..)
  | some f =>
    simp only [joinRows]
    apply length_flatMap_eq_mul _ (capNat (some f) r.length) l
    intro a _
    rw [length_extend_none]
    exact hits_length_of_true ht (some f) a r

private theorem inner_join_eq_nil_of_unsat {p : Pred} (hu : p.staticStatus.isUnsat = true)
    (fetch : Option Nat) (l r : Table) :
    joinRows .inner p l r fetch = [] := by
  cases fetch with
  | none =>
    simp only [joinRows]
    exact List.filter_eq_nil_iff.mpr (fun row _ => by simp [Pred.test_of_alwaysUnsat hu row])
  | some f =>
    simp only [joinRows]
    exact List.flatMap_eq_nil_iff.mpr (fun a _ => by simp [hits_eq_nil_of_unsat hu (some f) a r, extend])

theorem joinCardBound_sound (k : JoinKind) (p : Pred) (fetch : Option Nat)
    {bl br : CardBound} {l r : Table} (hl : bl.holds l) (hr : br.holds r) :
    (joinCardBound k p fetch bl br).holds (joinRows k p l r fetch) := by
  cases k with
  | inner =>
    unfold joinCardBound
    dsimp only
    by_cases hu : p.staticStatus.isUnsat = true
    · simp only [hu, ↓reduceIte]
      rw [inner_join_eq_nil_of_unsat hu fetch l r]
      exact CardBound.holds_exact []
    · simp only [hu, Bool.false_eq_true, ↓reduceIte]
      by_cases ht : p.staticStatus.isTrue = true
      · simp only [ht, ↓reduceIte]
        have hlen := inner_join_length_of_true ht fetch l r
        refine ⟨?_, fun u hbu => ?_⟩
        · rw [hlen]; exact Nat.mul_le_mul hl.1 (capNat_mono fetch hr.1)
        · rw [hlen]; exact optMul_sound hl.2 (capOpt_sound hr) hbu
      · simp only [ht, Bool.false_eq_true, ↓reduceIte]
        refine ⟨Nat.zero_le _, fun u hbu => ?_⟩
        exact Nat.le_trans (inner_join_length_le p fetch l r)
          (optMul_sound hl.2 (capOpt_sound hr) hbu)
  | semi =>
    unfold joinCardBound
    dsimp only
    by_cases hzero : (p.staticStatus.isUnsat || fetch == some 0 || br.upper == some 0) = true
    · simp only [hzero, ↓reduceIte]
      have hnil : joinRows .semi p l r fetch = [] := by
        simp only [joinRows]
        apply List.filter_eq_nil_iff.mpr
        intro a _
        simp only [Bool.or_eq_true] at hzero
        rcases hzero with (hu | hf0) | hr0
        · simp [hits_eq_nil_of_unsat hu fetch a r]
        · have : fetch = some 0 := by simpa using hf0
          subst this; simp [limitRows]
        · have hru : br.upper = some 0 := by simpa using hr0
          have hrnil : r = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (hr.2 0 hru))
          subst hrnil; cases fetch <;> simp [limitRows]
      rw [hnil]; exact CardBound.holds_exact []
    · simp only [hzero, Bool.false_eq_true, ↓reduceIte]
      by_cases hall : (p.staticStatus.isTrue && decide (br.lower > 0)) = true
      · simp only [hall, ↓reduceIte]
        have ⟨ht, hpos⟩ := Bool.and_eq_true _ _ |>.mp hall
        have hrpos : 0 < r.length := Nat.lt_of_lt_of_le (of_decide_eq_true hpos) hr.1
        have hfne0 : fetch ≠ some 0 := by
          intro hf0; subst hf0; simp at hzero
        have heq : joinRows .semi p l r fetch = l := by
          simp only [joinRows]
          apply List.filter_eq_self.mpr
          intro a _
          have hlen := hits_length_of_true ht fetch a r
          have hgt : 0 < (limitRows fetch (r.filter fun b => test p (a ++ b))).length := by
            rw [hlen]
            cases fetch with
            | none => exact hrpos
            | some f =>
              cases f with
              | zero => exact absurd rfl hfne0
              | succ f' => simp [capNat, Option.elim]; omega
          cases hlist : limitRows fetch (r.filter fun b => test p (a ++ b)) with
          | nil => simp [hlist] at hgt
          | cons _ _ => rfl
        rw [heq]; exact hl
      · simp only [hall, Bool.false_eq_true, ↓reduceIte]
        exact ⟨Nat.zero_le _, fun u hu => Nat.le_trans (List.length_filter_le _ _) (hl.2 u hu)⟩
  | anti =>
    unfold joinCardBound
    dsimp only
    by_cases hzero : (p.staticStatus.isUnsat || fetch == some 0 || br.upper == some 0) = true
    · simp only [hzero, ↓reduceIte]
      have heq : joinRows .anti p l r fetch = l := by
        simp only [joinRows]
        apply List.filter_eq_self.mpr
        intro a _
        simp only [Bool.or_eq_true] at hzero
        rcases hzero with (hu | hf0) | hr0
        · simp [hits_eq_nil_of_unsat hu fetch a r]
        · have : fetch = some 0 := by simpa using hf0
          subst this; simp [limitRows]
        · have hru : br.upper = some 0 := by simpa using hr0
          have hrnil : r = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (hr.2 0 hru))
          subst hrnil; cases fetch <;> simp [limitRows]
      rw [heq]; exact hl
    · simp only [hzero, Bool.false_eq_true, ↓reduceIte]
      by_cases hall : (p.staticStatus.isTrue && decide (br.lower > 0)) = true
      · simp only [hall, ↓reduceIte]
        have ⟨ht, hpos⟩ := Bool.and_eq_true _ _ |>.mp hall
        have hrpos : 0 < r.length := Nat.lt_of_lt_of_le (of_decide_eq_true hpos) hr.1
        have hfne0 : fetch ≠ some 0 := by
          intro hf0; subst hf0; simp at hzero
        have hnil : joinRows .anti p l r fetch = [] := by
          simp only [joinRows]
          apply List.filter_eq_nil_iff.mpr
          intro a _
          have hlen := hits_length_of_true ht fetch a r
          have hgt : 0 < (limitRows fetch (r.filter fun b => test p (a ++ b))).length := by
            rw [hlen]
            cases fetch with
            | none => exact hrpos
            | some f =>
              cases f with
              | zero => exact absurd rfl hfne0
              | succ f' => simp [capNat, Option.elim]; omega
          cases hlist : limitRows fetch (r.filter fun b => test p (a ++ b)) with
          | nil => simp [hlist] at hgt
          | cons _ _ => simp
        rw [hnil]; exact CardBound.holds_exact []
      · simp only [hall, Bool.false_eq_true, ↓reduceIte]
        exact ⟨Nat.zero_le _, fun u hu => Nat.le_trans (List.length_filter_le _ _) (hl.2 u hu)⟩
  | left w =>
    unfold joinCardBound
    dsimp only
    by_cases hzero : (p.staticStatus.isUnsat || fetch == some 0 || br.upper == some 0) = true
    · simp only [hzero, ↓reduceIte]
      have hlen : (joinRows (.left w) p l r fetch).length = l.length := by
        simp only [joinRows]
        have h := length_flatMap_eq_mul
          (fun a => extend a (some w) (limitRows fetch (r.filter fun b => test p (a ++ b)))) 1 l
          (by
            intro a _
            rw [length_extend_some]
            simp only [Bool.or_eq_true] at hzero
            rcases hzero with (hu | hf0) | hr0
            · simp [hits_eq_nil_of_unsat hu fetch a r]
            · have : fetch = some 0 := by simpa using hf0
              subst this; simp [limitRows]
            · have hru : br.upper = some 0 := by simpa using hr0
              have hrnil : r = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (hr.2 0 hru))
              subst hrnil; cases fetch <;> simp [limitRows])
        simpa using h
      exact ⟨hlen ▸ hl.1, fun u hu => hlen ▸ hl.2 u hu⟩
    · simp only [hzero, Bool.false_eq_true, ↓reduceIte]
      have hcapMax : ∀ u, (capOpt fetch br.upper).map (max 1) = some u →
          max 1 (capNat fetch r.length) ≤ u := by
        intro u hu
        cases hc : capOpt fetch br.upper with
        | none => simp [hc] at hu
        | some v =>
          simp [hc] at hu; subst hu
          exact Nat.max_le.mpr ⟨Nat.le_max_left _ _,
            Nat.le_trans (capOpt_sound hr v hc) (Nat.le_max_right _ _)⟩
      by_cases ht : p.staticStatus.isTrue = true
      · simp only [ht, ↓reduceIte]
        have hlen : (joinRows (.left w) p l r fetch).length =
            l.length * max 1 (capNat fetch r.length) := by
          simp only [joinRows]
          apply length_flatMap_eq_mul _ (max 1 (capNat fetch r.length)) l
          intro a _
          rw [length_extend_some, hits_length_of_true ht fetch a r]
        refine ⟨?_, fun u hu => ?_⟩
        · rw [hlen]
          exact Nat.mul_le_mul hl.1 (Nat.max_le.mpr ⟨Nat.le_max_left _ _,
            Nat.le_trans (capNat_mono fetch hr.1) (Nat.le_max_right _ _)⟩)
        · rw [hlen]
          exact optMul_sound hl.2 hcapMax hu
      · simp only [ht, Bool.false_eq_true, ↓reduceIte]
        refine ⟨?_, fun u hu => ?_⟩
        · have hge : l.length ≤ (joinRows (.left w) p l r fetch).length := by
            simp only [joinRows]
            have h := mul_le_length_flatMap
              (fun a => extend a (some w) (limitRows fetch (r.filter fun b => test p (a ++ b)))) 1 l
              (fun a _ => by rw [length_extend_some]; exact Nat.le_max_left _ _)
            simpa using h
          exact Nat.le_trans hl.1 hge
        · have hle : (joinRows (.left w) p l r fetch).length ≤
              l.length * max 1 (capNat fetch r.length) := by
            simp only [joinRows]
            apply length_flatMap_le_mul _ (max 1 (capNat fetch r.length)) l
            intro a _
            rw [length_extend_some]
            exact Nat.max_le.mpr ⟨Nat.le_max_left _ _,
              Nat.le_trans (hits_length_le p fetch a r) (Nat.le_max_right _ _)⟩
          exact Nat.le_trans hle (optMul_sound hl.2 hcapMax hu)
  | right w =>
    unfold joinCardBound
    dsimp only
    by_cases hzero : (p.staticStatus.isUnsat || bl.upper == some 0) = true
    · simp only [hzero, ↓reduceIte]
      have hlen : (joinRows (.right w) p l r fetch).length = r.length := by
        simp only [Bool.or_eq_true] at hzero
        rcases hzero with hu | hl0
        · simp only [joinRows, List.length_append, List.length_map]
          have h1 : (l.flatMap fun a =>
              extend a none (limitRows fetch (r.filter fun b => test p (a ++ b)))).length = 0 := by
            have := length_flatMap_eq_mul
              (fun a => extend a none (limitRows fetch (r.filter fun b => test p (a ++ b)))) 0 l
              (fun a _ => by simp [hits_eq_nil_of_unsat hu fetch a r, extend])
            simpa using this
          have h2 : r.filter (fun b => !(l.any fun a => test p (a ++ b))) = r :=
            List.filter_eq_self.mpr (fun b _ => by
              have : l.any (fun a => test p (a ++ b)) = false := by
                cases h : l.any (fun a => test p (a ++ b))
                · rfl
                · rcases List.any_eq_true.mp h with ⟨a, _, hab⟩
                  rw [Pred.test_of_alwaysUnsat hu (a ++ b)] at hab
                  cases hab
              simp [this])
          rw [h1, h2]; simp
        · have hlu : bl.upper = some 0 := by simpa using hl0
          have hlnil : l = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (hl.2 0 hlu))
          subst hlnil
          simp [joinRows]
      exact ⟨hlen ▸ hr.1, fun u hu => hlen ▸ hr.2 u hu⟩
    · simp only [hzero, Bool.false_eq_true, ↓reduceIte]
      by_cases hall : (p.staticStatus.isTrue && decide (bl.lower > 0)) = true
      · simp only [hall, ↓reduceIte]
        have ⟨ht, hpos⟩ := Bool.and_eq_true _ _ |>.mp hall
        have hlpos : 0 < l.length := Nat.lt_of_lt_of_le (of_decide_eq_true hpos) hl.1
        have hlen : (joinRows (.right w) p l r fetch).length = l.length * capNat fetch r.length := by
          simp only [joinRows, List.length_append, List.length_map]
          have h1 : (l.flatMap fun a =>
              extend a none (limitRows fetch (r.filter fun b => test p (a ++ b)))).length =
              l.length * capNat fetch r.length :=
            length_flatMap_eq_mul _ (capNat fetch r.length) l
              (fun a _ => by rw [length_extend_none, hits_length_of_true ht fetch a r])
          have h2 : r.filter (fun b => !(l.any fun a => test p (a ++ b))) = [] := by
            apply List.filter_eq_nil_iff.mpr
            intro b _
            cases l with
            | nil => simp at hlpos
            | cons a _ => simp [Pred.test_of_alwaysTrue ht (a ++ b)]
          rw [h1, h2]; simp
        refine ⟨?_, fun u hu => ?_⟩
        · rw [hlen]; exact Nat.mul_le_mul hl.1 (capNat_mono fetch hr.1)
        · rw [hlen]; exact optMul_sound hl.2 (capOpt_sound hr) hu
      · simp only [hall, Bool.false_eq_true, ↓reduceIte]
        cases fetch with
        | none =>
          have hlen : (joinRows (.right w) p l r none).length =
              (l.flatMap fun a => r.filter fun b => test p (a ++ b)).length +
              (r.filter fun b => !(l.any fun a => test p (a ++ b))).length := by
            simp only [joinRows, limitRows, List.length_append, List.length_map]
            congr 1
            rw [List.length_flatMap, List.length_flatMap]
            congr 1
            apply List.map_congr_left
            intro a _
            exact length_extend_none a _
          refine ⟨?_, fun u hu => ?_⟩
          · rw [hlen]; exact Nat.le_trans hr.1 (right_join_lower_bound (fun a b => test p (a ++ b)) l r)
          · rw [hlen]
            exact Nat.le_trans (right_join_upper_bound (fun a b => test p (a ++ b)) l r)
              (optMax_sound hr.2 (fun um hum => optMul_sound hl.2 hr.2 hum) hu)
        | some f =>
          refine ⟨Nat.zero_le _, fun u hu => ?_⟩
          simp only [joinRows, List.length_append, List.length_map]
          have h1 : (l.flatMap fun a =>
              extend a none (limitRows (some f) (r.filter fun b => test p (a ++ b)))).length ≤
              l.length * capNat (some f) r.length :=
            length_flatMap_le_mul _ (capNat (some f) r.length) l
              (fun a _ => by rw [length_extend_none]; exact hits_length_le p (some f) a r)
          have h2 : (r.filter fun b => !(l.any fun a => test p (a ++ b))).length ≤ r.length :=
            List.length_filter_le _ _
          exact Nat.le_trans (Nat.add_le_add h1 h2)
            (optAdd_sound (fun um hum => optMul_sound hl.2 (capOpt_sound hr) hum) hr.2 hu)
  | full u_w v_w =>
    unfold joinCardBound
    dsimp only
    by_cases hu : p.staticStatus.isUnsat = true
    · simp only [hu, ↓reduceIte]
      have hlen : (joinRows (.full u_w v_w) p l r fetch).length = l.length + r.length := by
        simp only [joinRows, List.length_append, List.length_map]
        have h1 : (l.flatMap fun a =>
            extend a (some v_w) (limitRows fetch (r.filter fun b => test p (a ++ b)))).length =
            l.length := by
          have := length_flatMap_eq_mul
            (fun a => extend a (some v_w) (limitRows fetch (r.filter fun b => test p (a ++ b)))) 1 l
            (fun a _ => by simp [hits_eq_nil_of_unsat hu fetch a r, extend])
          simpa using this
        have h2 : r.filter (fun b => !(l.any fun a => test p (a ++ b))) = r :=
          List.filter_eq_self.mpr (fun b _ => by
            have : l.any (fun a => test p (a ++ b)) = false := by
              cases h : l.any (fun a => test p (a ++ b))
              · rfl
              · rcases List.any_eq_true.mp h with ⟨a, _, hab⟩
                rw [Pred.test_of_alwaysUnsat hu (a ++ b)] at hab
                cases hab
            simp [this])
        rw [h1, h2]
      refine ⟨?_, fun u hbu => ?_⟩
      · rw [hlen]; exact Nat.add_le_add hl.1 hr.1
      · rw [hlen]; exact optAdd_sound hl.2 hr.2 hbu
    · simp only [hu, Bool.false_eq_true, ↓reduceIte]
      by_cases hl0 : (bl.upper == some 0) = true
      · simp only [hl0, ↓reduceIte]
        have hlu : bl.upper = some 0 := by simpa using hl0
        have hlnil : l = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (hl.2 0 hlu))
        subst hlnil
        have hlen : (joinRows (.full u_w v_w) p [] r fetch).length = r.length := by simp [joinRows]
        exact ⟨hlen ▸ hr.1, fun u hbu => hlen ▸ hr.2 u hbu⟩
      · simp only [hl0, Bool.false_eq_true, ↓reduceIte]
        by_cases hr0 : (br.upper == some 0) = true
        · simp only [hr0, ↓reduceIte]
          have hru : br.upper = some 0 := by simpa using hr0
          have hrnil : r = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (hr.2 0 hru))
          subst hrnil
          have hlen : (joinRows (.full u_w v_w) p l [] fetch).length = l.length := by
            simp only [joinRows, List.filter_nil, List.map_nil, List.append_nil]
            have := length_flatMap_eq_mul
              (fun a => extend a (some v_w) (limitRows fetch [])) 1 l
              (fun a _ => by cases fetch <;> simp [limitRows, extend])
            simpa using this
          exact ⟨hlen ▸ hl.1, fun u hbu => hlen ▸ hl.2 u hbu⟩
        · simp only [hr0, Bool.false_eq_true, ↓reduceIte]
          have hcapMax : ∀ u, (capOpt fetch br.upper).map (max 1) = some u →
              max 1 (capNat fetch r.length) ≤ u := by
            intro u hbu
            cases hc : capOpt fetch br.upper with
            | none => simp [hc] at hbu
            | some v =>
              simp [hc] at hbu; subst hbu
              exact Nat.max_le.mpr ⟨Nat.le_max_left _ _,
                Nat.le_trans (capOpt_sound hr v hc) (Nat.le_max_right _ _)⟩
          by_cases hall : (p.staticStatus.isTrue && decide (bl.lower > 0)) = true
          · simp only [hall, ↓reduceIte]
            have ⟨ht, hpos⟩ := Bool.and_eq_true _ _ |>.mp hall
            have hlpos : 0 < l.length := Nat.lt_of_lt_of_le (of_decide_eq_true hpos) hl.1
            have hlen : (joinRows (.full u_w v_w) p l r fetch).length =
                l.length * max 1 (capNat fetch r.length) := by
              simp only [joinRows, List.length_append, List.length_map]
              have h1 : (l.flatMap fun a =>
                  extend a (some v_w) (limitRows fetch (r.filter fun b => test p (a ++ b)))).length =
                  l.length * max 1 (capNat fetch r.length) :=
                length_flatMap_eq_mul _ (max 1 (capNat fetch r.length)) l
                  (fun a _ => by rw [length_extend_some, hits_length_of_true ht fetch a r])
              have h2 : r.filter (fun b => !(l.any fun a => test p (a ++ b))) = [] := by
                apply List.filter_eq_nil_iff.mpr
                intro b _
                cases l with
                | nil => simp at hlpos
                | cons a _ => simp [Pred.test_of_alwaysTrue ht (a ++ b)]
              rw [h1, h2]; simp
            refine ⟨?_, fun u hbu => ?_⟩
            · rw [hlen]
              exact Nat.mul_le_mul hl.1 (Nat.max_le.mpr ⟨Nat.le_max_left _ _,
                Nat.le_trans (capNat_mono fetch hr.1) (Nat.le_max_right _ _)⟩)
            · rw [hlen]
              exact optMul_sound hl.2 hcapMax hbu
          · simp only [hall, Bool.false_eq_true, ↓reduceIte]
            cases fetch with
            | none =>
              have hlen : (joinRows (.full u_w v_w) p l r none).length =
                  (l.flatMap fun a => extend a (some v_w) (r.filter fun b => test p (a ++ b))).length +
                  (r.filter fun b => !(l.any fun a => test p (a ++ b))).length := by
                simp [joinRows, limitRows]
              refine ⟨?_, fun u hbu => ?_⟩
              · rw [hlen]
                have hgeL : l.length ≤ (l.flatMap fun a =>
                    extend a (some v_w) (r.filter fun b => test p (a ++ b))).length := by
                  have := mul_le_length_flatMap
                    (fun a => extend a (some v_w) (r.filter fun b => test p (a ++ b))) 1 l
                    (fun a _ => by rw [length_extend_some]; exact Nat.le_max_left _ _)
                  simpa using this
                have hgeHits : (l.flatMap fun a => r.filter fun b => test p (a ++ b)).length ≤
                    (l.flatMap fun a =>
                      extend a (some v_w) (r.filter fun b => test p (a ++ b))).length :=
                  length_flatMap_le_of_le _ _ l
                    (fun a _ => by rw [length_extend_some]; exact Nat.le_max_right _ _)
                have hgeR := Nat.le_trans
                  (right_join_lower_bound (fun a b => test p (a ++ b)) l r)
                  (Nat.add_le_add_right hgeHits _)
                exact Nat.max_le.mpr ⟨Nat.le_trans hl.1 (Nat.le_trans hgeL (Nat.le_add_right _ _)),
                                      Nat.le_trans hr.1 hgeR⟩
              · rw [hlen]
                exact Nat.le_trans
                  (full_join_upper_bound (fun a b => test p (a ++ b)) v_w l r)
                  (optMax_sound (fun ua hua => optAdd_sound hl.2 hr.2 hua)
                    (fun um hum => optMul_sound hl.2 hr.2 hum) hbu)
            | some f =>
              refine ⟨?_, fun u hbu => ?_⟩
              · simp only [joinRows, List.length_append, List.length_map]
                have hgeL : l.length ≤ (l.flatMap fun a =>
                    extend a (some v_w) (limitRows (some f) (r.filter fun b => test p (a ++ b)))).length := by
                  have := mul_le_length_flatMap
                    (fun a => extend a (some v_w) (limitRows (some f) (r.filter fun b => test p (a ++ b)))) 1 l
                    (fun a _ => by rw [length_extend_some]; exact Nat.le_max_left _ _)
                  simpa using this
                exact Nat.le_trans hl.1 (Nat.le_trans hgeL (Nat.le_add_right _ _))
              · simp only [joinRows, List.length_append, List.length_map]
                have h1 : (l.flatMap fun a =>
                    extend a (some v_w) (limitRows (some f) (r.filter fun b => test p (a ++ b)))).length ≤
                    l.length * max 1 (capNat (some f) r.length) :=
                  length_flatMap_le_mul _ (max 1 (capNat (some f) r.length)) l
                    (fun a _ => by
                      rw [length_extend_some]
                      exact Nat.max_le.mpr ⟨Nat.le_max_left _ _,
                        Nat.le_trans (hits_length_le p (some f) a r) (Nat.le_max_right _ _)⟩)
                have h2 : (r.filter fun b => !(l.any fun a => test p (a ++ b))).length ≤ r.length :=
                  List.length_filter_le _ _
                exact Nat.le_trans (Nat.add_le_add h1 h2)
                  (optAdd_sound (fun um hum => optMul_sound hl.2 hcapMax hum) hr.2 hbu)

theorem asofCardBound_sound (spec : AsOf) {bl br : CardBound} {l r : Table}
    (hl : bl.holds l) (hr : br.holds r) :
    (asofCardBound spec bl br).holds (spec.run l r) := by
  unfold asofCardBound AsOf.run
  cases hrw : spec.rightWidth with
  | some w =>
    simp only [Option.isSome_some, ↓reduceIte]
    have hlen : (l.flatMap fun a =>
        let hit := (orderRows [{ col := spec.rightTime, descending := true }] r).find? fun b =>
          let ord := (Row.atCol b spec.rightTime).compare? (Row.atCol a spec.leftTime)
          ord.any (· != .gt) && test spec.condition (a ++ b)
        extend a (some w) hit.toList).length = l.length := by
      have := length_flatMap_eq_mul (fun a =>
        let hit := (orderRows [{ col := spec.rightTime, descending := true }] r).find? fun b =>
          let ord := (Row.atCol b spec.rightTime).compare? (Row.atCol a spec.leftTime)
          ord.any (· != .gt) && test spec.condition (a ++ b)
        extend a (some w) hit.toList) 1 l (fun a _ => by
          rw [length_extend_some]
          cases (orderRows [{ col := spec.rightTime, descending := true }] r).find? _ <;> simp)
      simpa using this
    exact ⟨hlen ▸ hl.1, fun u hu => hlen ▸ hl.2 u hu⟩
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    by_cases hzero : (br.upper == some 0 || spec.condition.staticStatus.isUnsat) = true
    · simp only [hzero, ↓reduceIte]
      have hnil : (l.flatMap fun a =>
          let hit := (orderRows [{ col := spec.rightTime, descending := true }] r).find? fun b =>
            let ord := (Row.atCol b spec.rightTime).compare? (Row.atCol a spec.leftTime)
            ord.any (· != .gt) && test spec.condition (a ++ b)
          extend a none hit.toList) = [] := by
        apply List.flatMap_eq_nil_iff.mpr
        intro a _
        simp only [Bool.or_eq_true] at hzero
        rcases hzero with hr0 | hu
        · have hru : br.upper = some 0 := by simpa using hr0
          have hrnil : r = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (hr.2 0 hru))
          have hord : orderRows [{ col := spec.rightTime, descending := true }] r = [] :=
            List.eq_nil_of_length_eq_zero (by rw [(orderRows_perm _ r).length_eq, hrnil]; rfl)
          simp [hord, extend]
        · have hfind : ((orderRows [{ col := spec.rightTime, descending := true }] r).find? fun b =>
              let ord := (Row.atCol b spec.rightTime).compare? (Row.atCol a spec.leftTime)
              ord.any (· != .gt) && test spec.condition (a ++ b)) = none := by
            apply List.find?_eq_none.mpr
            intro b _
            simp [Pred.test_of_alwaysUnsat hu (a ++ b)]
          simp [hfind, extend]
      rw [hnil]; exact CardBound.holds_exact []
    · simp only [hzero, Bool.false_eq_true, ↓reduceIte]
      refine ⟨Nat.zero_le _, fun u hu => ?_⟩
      have hle : (l.flatMap fun a =>
          let hit := (orderRows [{ col := spec.rightTime, descending := true }] r).find? fun b =>
            let ord := (Row.atCol b spec.rightTime).compare? (Row.atCol a spec.leftTime)
            ord.any (· != .gt) && test spec.condition (a ++ b)
          extend a none hit.toList).length ≤ l.length := by
        have := length_flatMap_le_mul (fun a =>
          let hit := (orderRows [{ col := spec.rightTime, descending := true }] r).find? fun b =>
            let ord := (Row.atCol b spec.rightTime).compare? (Row.atCol a spec.leftTime)
            ord.any (· != .gt) && test spec.condition (a ++ b)
          extend a none hit.toList) 1 l (fun a _ => by
            rw [length_extend_none]
            cases (orderRows [{ col := spec.rightTime, descending := true }] r).find? _ <;> simp)
        simpa using this
      exact Nat.le_trans hle (hl.2 u hu)

theorem repeatUnionCardBound_sound (spec : Iteration) {bl br : CardBound} {l r : Table}
    (hl : bl.holds l) (hr : br.holds r) :
    (repeatUnionCardBound spec bl br).holds (spec.run l r) := by
  unfold repeatUnionCardBound Iteration.run iterateRows
  refine ⟨?_, fun u hu => ?_⟩
  · cases hall : spec.all
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hge := le_length_iterateRows_go false
        (fun delta => (joinRows .inner spec.condition delta r).map (SummonDB.project spec.project))
        spec.limit l.eraseDups l.eraseDups
      have h1 := min_one_le_length_eraseDups l
      exact Nat.le_trans (Nat.le_min.mpr ⟨Nat.min_le_left _ _,
        Nat.le_trans (Nat.min_le_right _ _) hl.1⟩) (Nat.le_trans h1 hge)
    · simp only [↓reduceIte]
      have hge := le_length_iterateRows_go true
        (fun delta => (joinRows .inner spec.condition delta r).map (SummonDB.project spec.project))
        spec.limit l l
      exact Nat.le_trans hl.1 hge
  · let adv := fun delta =>
      (joinRows .inner spec.condition delta r).map (SummonDB.project spec.project)
    let init := if spec.all then l else l.eraseDups
    have hinit : init.length ≤ l.length := by
      dsimp only [init]
      cases spec.all
      · exact length_eraseDups_le l
      · exact Nat.le_refl _
    have hadv_r : ∀ d, (adv d).length ≤ d.length * r.length := by
      intro d
      simp only [adv, List.length_map]
      simpa [capNat, Option.elim] using inner_join_length_le spec.condition none d r
    by_cases hl0 : (bl.upper == some 0) = true
    · simp only [hl0, ↓reduceIte] at hu
      cases hu
      have hlu : bl.upper = some 0 := by simpa using hl0
      have hlnil : l = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (hl.2 0 hlu))
      have hinit0 : init.length = 0 := Nat.le_zero.mp (by simpa [hlnil] using hinit)
      have hle := length_iterateRows_go_le spec.all adv r.length hadv_r spec.limit init init
      rw [hinit0] at hle
      have hru : repeatUpper 0 0 r.length spec.limit = 0 := by
        cases spec.limit <;> simp [repeatUpper]
      rw [hru] at hle
      exact hle
    · simp only [hl0, Bool.false_eq_true, ↓reduceIte] at hu
      by_cases hstop : (spec.limit == 0 || br.upper == some 0 || spec.condition.staticStatus.isUnsat) = true
      · simp only [hstop, ↓reduceIte] at hu
        have hlu : l.length ≤ u := hl.2 u hu
        simp only [Bool.or_eq_true] at hstop
        rcases hstop with (hlim | hr0) | hunsat
        · have hlim0 : spec.limit = 0 := by simpa using hlim
          rw [hlim0]; simp only [iterateRows.go]; exact Nat.le_trans hinit hlu
        · have hru : br.upper = some 0 := by simpa using hr0
          have hrnil : r = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (hr.2 0 hru))
          have hadv0 : ∀ d, (adv d).length ≤ d.length * 0 := by
            intro d; simpa [hrnil] using hadv_r d
          have hle := length_iterateRows_go_le spec.all adv 0 hadv0 spec.limit init init
          rw [repeatUpper_zero_r] at hle
          exact Nat.le_trans hle (Nat.le_trans hinit hlu)
        · have hadv0 : ∀ d, (adv d).length ≤ d.length * 0 := by
            intro d; simp [adv, inner_join_eq_nil_of_unsat hunsat none d r]
          have hle := length_iterateRows_go_le spec.all adv 0 hadv0 spec.limit init init
          rw [repeatUpper_zero_r] at hle
          exact Nat.le_trans hle (Nat.le_trans hinit hlu)
      · simp only [hstop, Bool.false_eq_true, ↓reduceIte] at hu
        cases hlu : bl.upper <;> cases hru : br.upper <;> simp [hlu, hru] at hu
        rename_i s rk
        subst hu
        have hs : init.length ≤ s := Nat.le_trans hinit (hl.2 s hlu)
        have hrk : r.length ≤ rk := hr.2 rk hru
        have hadv_rk : ∀ d, (adv d).length ≤ d.length * rk :=
          fun d => Nat.le_trans (hadv_r d) (Nat.mul_le_mul_left _ hrk)
        have hle := length_iterateRows_go_le spec.all adv rk hadv_rk spec.limit init init
        exact Nat.le_trans hle (repeatUpper_mono spec.limit init.length s init.length s hs hs)

theorem tableModifyCardBound_sound (op : Modification) {bold binput : CardBound}
    {old input : Table} (hold : bold.holds old) (hin : binput.holds input) :
    (tableModifyCardBound op bold binput).holds (op.run old input) := by
  cases op with
  | insert =>
    simp only [tableModifyCardBound, Modification.run, CardBound.add, CardBound.holds, List.length_append]
    exact ⟨Nat.add_le_add hold.1 hin.1, fun u hu => optAdd_sound hold.2 hin.2 hu⟩
  | delete =>
    simpa [tableModifyCardBound, Modification.run, setRows] using
      minusCardBound_sound true hold hin
  | update p es =>
    simp only [tableModifyCardBound, Modification.run]
    have hlen := length_updateRows (test p) (project es) old input
    exact ⟨hlen ▸ hold.1, fun u hu => hlen ▸ hold.2 u hu⟩

/-- Master per-node soundness theorem for `Node.cardBound`. -/
theorem Node.cardBound_sound (tb : TableBounds) (db : DB) (hdb : tb.holds db)
    (a : Nat → CardBound) (b : Nat → Table) (hab : ∀ i, (a i).holds (b i)) (n : Node) :
    (Node.cardBound tb a n).holds (n.exec db b) := by
  cases n with
  | scan name => exact hdb name
  | values _ rows => exact CardBound.holds_exact rows
  | tableFunctionScan fn =>
    cases fn with
    | series x y d =>
      refine ⟨?_, fun u hu => ?_⟩
      · simp [Node.cardBound, Node.exec, TableFunction.run, CardBound.exact]
      · simp only [Node.cardBound, CardBound.exact, Option.some.injEq] at hu
        subst hu
        simp [Node.exec, TableFunction.run]
  | filter p i => exact filterCardBound_sound p (hab i)
  | project es i =>
    have hlen : ((b i).map (SummonDB.project es)).length = (b i).length := List.length_map ..
    exact ⟨hlen ▸ (hab i).1, fun u hu => hlen ▸ (hab i).2 u hu⟩
  | «calc» p es i =>
    have h := filterCardBound_sound p (hab i)
    have hlen : (((b i).filter (test p)).map (SummonDB.project es)).length =
        ((b i).filter (test p)).length := List.length_map ..
    exact ⟨hlen ▸ h.1, fun u hu => hlen ▸ h.2 u hu⟩
  | join k p i j => exact joinCardBound_sound k p none (hab i) (hab j)
  | correlate k p fetch i j => exact joinCardBound_sound k p fetch (hab i) (hab j)
  | aggregate spec i => exact aggregateCardBound_sound spec (hab i)
  | sort keys off fetch i => exact sortCardBound_sound keys off fetch (hab i)
  | window spec i =>
    have hlen := length_window_run spec (b i)
    exact ⟨hlen ▸ (hab i).1, fun u hu => hlen ▸ (hab i).2 u hu⟩
  | union all i j => exact unionCardBound_sound all (hab i) (hab j)
  | intersect all i j => exact intersectCardBound_sound all (hab i) (hab j)
  | minus all i j => exact minusCardBound_sound all (hab i) (hab j)
  | exchange _ i => exact hab i
  | sortExchange _ keys i =>
    have hlen := (orderRows_perm keys (b i)).length_eq
    exact ⟨hlen ▸ (hab i).1, fun u hu => hlen ▸ (hab i).2 u hu⟩
  | tableSpool i => exact hab i
  | uncollect c ord i =>
    simp only [Node.cardBound, Node.exec]
    split
    · rename_i hi0
      have hiu : (a i).upper = some 0 := by simpa using hi0
      have hnil : b i = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp ((hab i).2 0 hiu))
      rw [hnil]; exact CardBound.holds_exact []
    · exact CardBound.holds_unknown _
  | snapshot _ _ _ i =>
    exact ⟨Nat.zero_le _, fun u hu => Nat.le_trans (List.length_filter_le _ _) ((hab i).2 u hu)⟩
  | repeatUnion spec i j => exact repeatUnionCardBound_sound spec (hab i) (hab j)
  | matchRows _ _ => exact CardBound.holds_unknown _
  | asofJoin spec i j => exact asofCardBound_sound spec (hab i) (hab j)
  | tableModify name op i => exact tableModifyCardBound_sound op (hdb name) (hab i)

/-! ## `Property` Instance and DAG Lifting -/

/-- Certified cardinality-bound `Property` parameterized by explicit `TableBounds`. -/
def cardProperty (tb : TableBounds := TableBounds.none) : Property CardBound where
  derive := Node.cardBound tb
  holds := CardBound.holds
  requires := tb.holds
  empty := CardBound.holds_default []
  sound := Node.cardBound_sound tb

/-- Tabulate certified cardinality bounds for every node in a relational DAG. -/
def cardBounds (tb : TableBounds := TableBounds.none) (g : Graph) : List CardBound :=
  tabulate (Node.cardBound tb) g

/-- Certified cardinality bound of the root node (offset 0) of a relational DAG. -/
def graphCardBound (tb : TableBounds := TableBounds.none) (g : Graph) : CardBound :=
  read (cardBounds tb g) 0

/-- DAG lifting: every node's derived bound holds on its materialized table. -/
theorem cardBounds_sound (tb : TableBounds) (db : DB) (h : tb.holds db) (g : Graph) (i : Nat) :
    (read (cardBounds tb g) i).holds (read (tables db g) i) :=
  (cardProperty tb).correct db h g i

/-- Root DAG lifting under explicit `TableBounds` assumptions. -/
theorem graphCardBound_sound (tb : TableBounds) (db : DB) (h : tb.holds db) (g : Graph) :
    (graphCardBound tb g).holds (eval db g) :=
  cardBounds_sound tb db h g 0

/-- Unconditional DAG lifting with no database assumptions (`TableBounds.none`). -/
theorem graphCardBound_unconditional (db : DB) (g : Graph) :
    (graphCardBound TableBounds.none g).holds (eval db g) :=
  graphCardBound_sound TableBounds.none db (TableBounds.holds_none db) g

/-! ## Proof-Producing Queries for Rule Authors -/

theorem eval_eq_nil_of_isEmpty {tb : TableBounds} {db : DB} (h : tb.holds db) {g : Graph}
    (he : (graphCardBound tb g).isEmpty = true) : eval db g = [] :=
  CardBound.eq_nil_of_isEmpty he (graphCardBound_sound tb db h g)

theorem eval_ne_nil_of_isNonEmpty {tb : TableBounds} {db : DB} (h : tb.holds db) {g : Graph}
    (hne : (graphCardBound tb g).isNonEmpty = true) : eval db g ≠ [] :=
  CardBound.ne_nil_of_isNonEmpty hne (graphCardBound_sound tb db h g)

theorem eval_length_le_one_of_atMostOne {tb : TableBounds} {db : DB} (h : tb.holds db) {g : Graph}
    (h1 : (graphCardBound tb g).atMostOne = true) : (eval db g).length ≤ 1 :=
  CardBound.length_le_one_of_atMostOne h1 (graphCardBound_sound tb db h g)

theorem eval_length_eq_one_of_isSingleton {tb : TableBounds} {db : DB} (h : tb.holds db) {g : Graph}
    (hs : (graphCardBound tb g).isSingleton = true) : (eval db g).length = 1 :=
  CardBound.length_eq_one_of_isSingleton hs (graphCardBound_sound tb db h g)

theorem eval_length_eq_of_exact? {tb : TableBounds} {db : DB} (h : tb.holds db) {g : Graph} {n : Nat}
    (he : (graphCardBound tb g).exact? = some n) : (eval db g).length = n :=
  CardBound.length_eq_of_exact? he (graphCardBound_sound tb db h g)

end DAG
end SummonDB
