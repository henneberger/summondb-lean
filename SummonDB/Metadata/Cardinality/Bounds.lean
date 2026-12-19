import SummonDB.Metadata.Properties
import SummonDB.Semantics.Predicates

namespace SummonDB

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

end SummonDB
