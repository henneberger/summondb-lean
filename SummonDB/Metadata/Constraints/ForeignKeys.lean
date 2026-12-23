import SummonDB.Metadata.Constraints.Catalog

/-!
# Foreign-Key and Certified Exact-Row-Count Metadata Constraints

Table-level foreign-key constraints and certified exact base-table row counts,
separated from approximate statistics and factorization rules.
-/

namespace SummonDB

/-- Table-level foreign key constraint: every non-null key value in `child.childCol`
exists in `parent.parentCol`. -/
def ForeignKeyOn (child : Table) (childCol : Nat) (parent : Table) (parentCol : Nat) : Prop :=
  ∀ r ∈ child, Row.atCol r childCol ≠ .null →
    ∃ l ∈ parent, Row.atCol l parentCol = Row.atCol r childCol

theorem ForeignKeyOn.of_subset {child₁ child₂ parent : Table} {cCol pCol : Nat}
    (hsub : ∀ r ∈ child₁, r ∈ child₂) (hfk : ForeignKeyOn child₂ cCol parent pCol) :
    ForeignKeyOn child₁ cCol parent pCol :=
  fun r hr hnn => hfk r (hsub r hr) hnn

/-- Declared foreign-key constraint `childTable.childCol → parentTable.parentCol`. -/
structure ForeignKeySpec where
  childTable : String
  childCol : Nat
  parentTable : String
  parentCol : Nat
  deriving Repr, DecidableEq

/-- Supplied catalog of declared foreign keys, strictly separated from unconditional
derivations and approximate statistics. -/
structure ForeignKeys where
  specs : List ForeignKeySpec := []
  deriving Repr, DecidableEq

namespace ForeignKeys

/-- Empty foreign-key catalog: valid unconditionally for every database `db`. -/
def none : ForeignKeys := {}

/-- Database validity predicate certifying that `db` satisfies every declared foreign key. -/
def holds (fks : ForeignKeys) (db : DB) : Prop :=
  ∀ fk ∈ fks.specs, ForeignKeyOn (db fk.childTable) fk.childCol (db fk.parentTable) fk.parentCol

theorem holds_none (db : DB) : ForeignKeys.none.holds db := by
  intro _ h; cases h

/-- Decidable lookup for a declared foreign key `childTable.childCol → parentTable.parentCol`. -/
def hasFK (fks : ForeignKeys) (childTable : String) (childCol : Nat)
    (parentTable : String) (parentCol : Nat) : Bool :=
  fks.specs.any fun fk =>
    fk.childTable == childTable && fk.childCol == childCol &&
    fk.parentTable == parentTable && fk.parentCol == parentCol

theorem hasFK_sound {fks : ForeignKeys} {db : DB} (hdb : fks.holds db)
    {childTable parentTable : String} {childCol parentCol : Nat}
    (h : fks.hasFK childTable childCol parentTable parentCol = true) :
    ForeignKeyOn (db childTable) childCol (db parentTable) parentCol := by
  unfold hasFK at h
  rcases List.any_eq_true.mp h with ⟨fk, hmem, hmatch⟩
  simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
  rcases hmatch with ⟨⟨⟨hc, hcc⟩, hp⟩, hpc⟩
  subst hc; subst hcc; subst hp; subst hpc
  exact hdb fk hmem

end ForeignKeys

/-- Certified exact base-table row counts (e.g., from an Iceberg snapshot manifest when no
delete files are active). Never populated from approximate `Stats.rows`. -/
structure ExactRowCounts where
  rowCount : String → Option Nat := fun _ => none

namespace ExactRowCounts

/-- Empty exact-count map: valid unconditionally for every database `db`. -/
def none : ExactRowCounts := {}

/-- Build `ExactRowCounts` from an association list of `(tableName, exactRowCount)`. -/
def ofList (xs : List (String × Nat)) : ExactRowCounts where
  rowCount name := xs.lookup name

/-- Database validity predicate certifying that every supplied exact row count matches `db`. -/
def holds (ec : ExactRowCounts) (db : DB) : Prop :=
  ∀ name n, ec.rowCount name = some n → (db name).length = n

theorem holds_none (db : DB) : ExactRowCounts.none.holds db := by
  intro _ _ h; cases h

end ExactRowCounts

end SummonDB
