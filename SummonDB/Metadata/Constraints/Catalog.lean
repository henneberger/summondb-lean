import SummonDB.Metadata.Cardinality.Bounds
import Batteries.Data.List.Pairwise

namespace SummonDB.DAG

/-!
# Certified Catalog Constraints

Separates **unconditional** derivations (valid for every `db : DB`) from **supplied**
catalog constraints (`TableConstraints`) that carry an explicit database hypothesis
`TableConstraints.holds cs db`.
-/

/-- A column `c` is guaranteed non-null across all rows of `t`. -/
def NonNullOn (t : Table) (c : Nat) : Prop :=
  ∀ r ∈ t, Row.atCol r c ≠ .null

/-- Every row in `t` has a distinct key tuple on columns `cols` (strict uniqueness, including NULLs). -/
def StrictKey (t : Table) (cols : List Nat) : Prop :=
  (t.map fun r => cols.map (Row.atCol r)).Nodup

/-- SQL uniqueness constraint on columns `cols`:
- `nullsNotDistinct = true` (`UNIQUE NULLS NOT DISTINCT`): every row's key tuple is unique.
- `nullsNotDistinct = false` (standard SQL `UNIQUE`): key tuples are unique among rows where
  every key column is non-`NULL`. -/
def KeyValid (t : Table) (cols : List Nat) (nullsNotDistinct : Bool) : Prop :=
  if nullsNotDistinct then
    StrictKey t cols
  else
    StrictKey (t.filter fun r => cols.all fun c => Row.atCol r c != .null) cols

/-- A declared candidate key on a base table. -/
structure CandidateKeySpec where
  cols : List Nat
  nullsNotDistinct : Bool := false
  deriving Repr, DecidableEq

/-- A functional dependency `lhs → rhs` over column indices. -/
structure FunctionalDep where
  lhs : List Nat
  rhs : Nat
  deriving Repr, DecidableEq

/-- Semantic validity of a functional dependency `lhs → rhs` on table `t`. -/
def FunctionalDep.holds (fd : FunctionalDep) (t : Table) : Prop :=
  ∀ r₁ ∈ t, ∀ r₂ ∈ t,
    fd.lhs.map (Row.atCol r₁) = fd.lhs.map (Row.atCol r₂) →
    Row.atCol r₁ fd.rhs = Row.atCol r₂ fd.rhs

/-- Check whether a declared candidate key yields a `StrictKey` given known non-null columns. -/
def usableKey (nonNull : List Nat) (cols : List Nat) (nullsNotDistinct : Bool) : Bool :=
  nullsNotDistinct || cols.all (nonNull.contains ·)

/-- Supplied per-table catalog constraints, kept strictly separate from statistical estimates. -/
structure TableConstraints where
  bounds : TableBounds := TableBounds.none
  nonNull : String → List Nat := fun _ => []
  keys : String → List CandidateKeySpec := fun _ => []
  fds : String → List FunctionalDep := fun _ => []

namespace TableConstraints

/-- Empty constraints: valid unconditionally for every database `db`. -/
def none : TableConstraints := {}

/-- Explicit database hypothesis certifying that `db` satisfies every supplied constraint. -/
def holds (cs : TableConstraints) (db : DB) : Prop :=
  cs.bounds.holds db ∧
  (∀ name c, c ∈ cs.nonNull name → NonNullOn (db name) c) ∧
  (∀ name ck, ck ∈ cs.keys name → KeyValid (db name) ck.cols ck.nullsNotDistinct) ∧
  (∀ name fd, fd ∈ cs.fds name → fd.holds (db name))

theorem holds_none (db : DB) : TableConstraints.none.holds db := by
  refine ⟨TableBounds.holds_none db, ?_, ?_, ?_⟩ <;> intro _ _ h <;> cases h

/-- Build `TableConstraints` from association lists for base tables. -/
def ofLists
    (bounds : List (String × CardBound) := [])
    (nonNull : List (String × List Nat) := [])
    (keys : List (String × List CandidateKeySpec) := [])
    (fds : List (String × List FunctionalDep) := []) : TableConstraints where
  bounds := TableBounds.ofList bounds
  nonNull name := (nonNull.lookup name).getD []
  keys name := (keys.lookup name).getD []
  fds name := (fds.lookup name).getD []

end TableConstraints

/-! ## Core Constraint Soundness Lemmas -/

theorem NonNullOn.empty (c : Nat) : NonNullOn [] c := fun _ hr => nomatch hr

theorem NonNullOn.lt_length {t : Table} {c : Nat} (h : NonNullOn t c) {r : Row} (hr : r ∈ t) :
    c < r.length := by
  by_contra hge
  have hnone : r[c]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hge)
  have hnull : Row.atCol r c = .null := by simp [Row.atCol, hnone]
  exact h r hr hnull

theorem StrictKey.empty (cols : List Nat) : StrictKey [] cols := List.nodup_nil

theorem usableKey_sound {t : Table} {nonNull cols : List Nat} {nnd : Bool}
    (hnn : ∀ c ∈ nonNull, NonNullOn t c)
    (hkv : KeyValid t cols nnd)
    (hu : usableKey nonNull cols nnd = true) :
    StrictKey t cols := by
  cases nnd with
  | true => exact hkv
  | false =>
    have hall : cols.all (nonNull.contains ·) = true := by simpa [usableKey] using hu
    have hkeep : t.filter (fun r => cols.all fun c => Row.atCol r c != .null) = t := by
      apply List.filter_eq_self.mpr
      intro r hr
      apply List.all_eq_true.mpr
      intro c hc
      have hmem : c ∈ nonNull := List.contains_iff_mem.mp (List.all_eq_true.mp hall c hc)
      have hne : Row.atCol r c ≠ .null := hnn c hmem r hr
      simp [bne_iff_ne, hne]
    simpa [KeyValid, hkeep] using hkv

theorem StrictKey.nodup {t : Table} {cols : List Nat} (hk : StrictKey t cols) : t.Nodup :=
  (List.pairwise_map.mp hk).imp fun hne heq => hne (congrArg (fun r => cols.map (Row.atCol r)) heq)

theorem StrictKey.determines {t : Table} {cols : List Nat} (hk : StrictKey t cols)
    {r₁ r₂ : Row} (h₁ : r₁ ∈ t) (h₂ : r₂ ∈ t)
    (heq : cols.map (Row.atCol r₁) = cols.map (Row.atCol r₂)) : r₁ = r₂ := by
  induction t with
  | nil => nomatch h₁
  | cons x xs ih =>
    rw [StrictKey, List.map_cons, List.nodup_cons] at hk
    rcases List.mem_cons.mp h₁ with rfl | h₁' <;> rcases List.mem_cons.mp h₂ with rfl | h₂'
    · rfl
    · exact False.elim (hk.1 (List.mem_map.mpr ⟨r₂, h₂', heq.symm⟩))
    · exact False.elim (hk.1 (List.mem_map.mpr ⟨r₁, h₁', heq⟩))
    · exact ih hk.2 h₁' h₂'

theorem StrictKey.toFunctionalDep {t : Table} {cols : List Nat} (hk : StrictKey t cols) (rhs : Nat) :
    (FunctionalDep.mk cols rhs).holds t := by
  intro r₁ h₁ r₂ h₂ heq
  rw [hk.determines h₁ h₂ heq]

theorem StrictKey.filter {t : Table} {cols : List Nat} (p : Row → Bool)
    (hk : StrictKey t cols) : StrictKey (t.filter p) cols := by
  induction t with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [StrictKey, List.map_cons, List.nodup_cons] at hk
    simp only [List.filter_cons]
    split
    · rw [StrictKey, List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hk.2⟩
      intro hmem
      rcases List.mem_map.mp hmem with ⟨y, hy, heq⟩
      exact hk.1 (List.mem_map.mpr ⟨y, (List.mem_filter.mp hy).1, heq⟩)
    · exact ih hk.2

theorem StrictKey.of_perm {t₁ t₂ : Table} {cols : List Nat}
    (hp : t₁.Perm t₂) (hk : StrictKey t₁ cols) : StrictKey t₂ cols :=
  (hp.map _).nodup_iff.mp hk

theorem StrictKey.drop {t : Table} {cols : List Nat} (n : Nat) (hk : StrictKey t cols) :
    StrictKey (t.drop n) cols := by
  have h : (t.map fun r => cols.map (Row.atCol r)).Nodup := hk
  simpa [StrictKey, List.map_drop] using h.drop

theorem StrictKey.take {t : Table} {cols : List Nat} (n : Nat) (hk : StrictKey t cols) :
    StrictKey (t.take n) cols := by
  have h : (t.map fun r => cols.map (Row.atCol r)).Nodup := hk
  simpa [StrictKey, List.map_take] using h.take

theorem StrictKey.of_map_inj {t : Table} {f : Row → Row} {cols cols' : List Nat}
    (hinj : ∀ r₁ ∈ t, ∀ r₂ ∈ t,
      cols'.map (Row.atCol (f r₁)) = cols'.map (Row.atCol (f r₂)) →
      cols.map (Row.atCol r₁) = cols.map (Row.atCol r₂))
    (hk : StrictKey t cols) : StrictKey (t.map f) cols' := by
  induction t with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [StrictKey, List.map_cons, List.nodup_cons] at hk
    rw [StrictKey, List.map_cons, List.map_cons, List.nodup_cons]
    refine ⟨?_, ih (fun r₁ h₁ r₂ h₂ => hinj r₁ (List.mem_cons_of_mem x h₁) r₂ (List.mem_cons_of_mem x h₂)) hk.2⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨_, hfx, heq⟩
    rcases List.mem_map.mp hfx with ⟨y, hy, rfl⟩
    exact hk.1 (List.mem_map.mpr ⟨y, hy, hinj y (List.mem_cons_of_mem x hy) x (List.mem_cons_self ..) heq⟩)

theorem FunctionalDep.empty (fd : FunctionalDep) : fd.holds [] :=
  fun _ h₁ => nomatch h₁

theorem FunctionalDep.of_subset {t₁ t₂ : Table} {fd : FunctionalDep}
    (hsub : ∀ r ∈ t₁, r ∈ t₂) (h : fd.holds t₂) : fd.holds t₁ :=
  fun r₁ h₁ r₂ h₂ heq => h r₁ (hsub r₁ h₁) r₂ (hsub r₂ h₂) heq

end SummonDB.DAG
