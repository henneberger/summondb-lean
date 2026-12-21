import SummonDB.Metadata.Cardinality.Bounds
import SummonDB.Metadata.Constraints.Catalog
import SummonDB.Factorization.LeftJoinHistogram
import SummonDB.Statistics.Distributions
import SummonDB.IR

/-!
# Snapshot-Scoped Sparse Evidence Contract

Defines the snapshot-scoped sparse cardinality and metadata evidence contract used to
drive conditional optimization without compromising the unconditional soundness of
`OptimizationResult.sound`.

Key properties:
- **Sparse coverage**: `EvidenceBundle.toTableBounds` maps only accepted sources present
  in `base` and leaves every other source `CardBound.unknown`.
- **Safe delete handling**: `resolveVisibleBound` produces an exact count only when
  there are no equality deletes and distinct deleted positions are resolved; otherwise
  it returns an upper bound (`CardBound.atMost physicalRecords`) and never subtracts
  delete-file record totals.
- **Revalidation**: `EvidenceBundle.revalidates` checks every base dependency against
  live snapshot bindings on `tableUuid`, `snapshotId`, `schemaId`, `deleteFiles`,
  `equalityDeletes`, and `positionDeletes`.
-/

namespace SummonDB
open DAG

/-- Reason why evidence for a base scan or observation was rejected or unavailable. -/
inductive EvidenceRejection where
  | missing
  | unsupported
  | timedOut
  | stale
  | conflict
  | incompleteObservation
  | volatile
  deriving Repr, DecidableEq, Hashable

/-- Pinned table-snapshot identity and delete-file coverage for a bound scan. -/
structure SnapshotBinding where
  tableUuid : String
  snapshotId : Nat
  schemaId : Nat := 0
  formatVersion : Nat := 3
  deleteFiles : Nat := 0
  equalityDeletes : Nat := 0
  positionDeletes : Nat := 0
  deriving Repr, DecidableEq, Hashable

namespace SnapshotBinding

/-- Revalidation match check comparing the pinned table, snapshot, schema, and delete counts. -/
def matchesLive (a b : SnapshotBinding) : Bool :=
  a.tableUuid == b.tableUuid &&
  a.snapshotId == b.snapshotId &&
  a.schemaId == b.schemaId &&
  a.deleteFiles == b.deleteFiles &&
  a.equalityDeletes == b.equalityDeletes &&
  a.positionDeletes == b.positionDeletes

theorem matchesLive_refl (a : SnapshotBinding) : a.matchesLive a = true := by
  simp [matchesLive]

theorem matchesLive_symm {a b : SnapshotBinding} (h : a.matchesLive b = true) :
    b.matchesLive a = true := by
  simp only [matchesLive, Bool.and_eq_true, beq_iff_eq] at h ⊢
  rcases h with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
  exact ⟨⟨⟨⟨⟨h1.symm, h2.symm⟩, h3.symm⟩, h4.symm⟩, h5.symm⟩, h6.symm⟩

end SnapshotBinding

/-- Certified snapshot-scoped cardinality evidence for a single base table scan. -/
structure BaseScanEvidence where
  source : String
  binding : SnapshotBinding
  bound : CardBound
  exactCount : Option Nat := none
  rejection : Option EvidenceRejection := none
  deriving Repr, DecidableEq, Hashable

namespace BaseScanEvidence

/-- Semantic satisfaction of a base scan's certified bound and optional exact row count. -/
def holds (e : BaseScanEvidence) (db : DB) : Prop :=
  e.bound.holds (db e.source) ∧ ∀ n, e.exactCount = some n → (db e.source).length = n

/-- Check that the interval bound and optional exact count are mutually consistent. -/
def isConsistent (e : BaseScanEvidence) : Bool :=
  e.bound.upper.all (fun u => decide (e.bound.lower ≤ u)) &&
  match e.exactCount with
  | none => true
  | some n => decide (e.bound.lower ≤ n) && e.bound.upper.all (fun u => decide (n ≤ u))

/-- Evidence is usable only when unrejected and internally consistent. -/
def isAccepted (e : BaseScanEvidence) : Bool :=
  e.rejection.isNone && e.isConsistent

/-- Tightest certified `CardBound` combining `bound` with `exactCount` when present. -/
def effectiveBound (e : BaseScanEvidence) : CardBound :=
  match e.exactCount with
  | some n => e.bound.meet (CardBound.exact n)
  | none => e.bound

theorem effectiveBound_holds {e : BaseScanEvidence} {db : DB} (h : e.holds db) :
    e.effectiveBound.holds (db e.source) := by
  unfold effectiveBound
  cases he : e.exactCount with
  | none => exact h.1
  | some n =>
    have hlen : (db e.source).length = n := h.2 n he
    exact CardBound.holds_meet h.1 (hlen ▸ CardBound.holds_exact (db e.source))

end BaseScanEvidence

/-- Resolve a visible base-scan cardinality bound from physical record totals and delete
    information. Produces an exact count only when no equality deletes apply and distinct
    deleted positions are resolved; otherwise returns an upper bound only and never
    subtracts delete-file record totals. -/
def resolveVisibleBound (physicalRecords : Nat) (deletedPositions : Option Nat)
    (hasEqualityDeletes : Bool) : CardBound :=
  match hasEqualityDeletes, deletedPositions with
  | false, some d => CardBound.exact (physicalRecords - d)
  | _, _ => CardBound.atMost physicalRecords

theorem resolveVisibleBound_no_deletes (physicalRecords : Nat) :
    resolveVisibleBound physicalRecords (some 0) false = CardBound.exact physicalRecords := by
  simp [resolveVisibleBound]

theorem resolveVisibleBound_equalityDeletes_atMost (physicalRecords : Nat)
    (deletedPositions : Option Nat) :
    resolveVisibleBound physicalRecords deletedPositions true = CardBound.atMost physicalRecords := by
  rfl

theorem resolveVisibleBound_unresolved_atMost (physicalRecords : Nat)
    (hasEqualityDeletes : Bool) :
    resolveVisibleBound physicalRecords none hasEqualityDeletes = CardBound.atMost physicalRecords := by
  cases hasEqualityDeletes <;> rfl

theorem resolveVisibleBound_upper_le (physicalRecords : Nat) (deletedPositions : Option Nat)
    (hasEqualityDeletes : Bool) {u : Nat}
    (hu : (resolveVisibleBound physicalRecords deletedPositions hasEqualityDeletes).upper = some u) :
    u ≤ physicalRecords := by
  cases hasEqualityDeletes with
  | true =>
    simp [resolveVisibleBound, CardBound.atMost] at hu
    omega
  | false =>
    cases deletedPositions with
    | none =>
      simp [resolveVisibleBound, CardBound.atMost] at hu
      omega
    | some d =>
      simp [resolveVisibleBound, CardBound.exact] at hu
      omega

/-- Resolve a filtered scan cardinality bound from proven all-pass live rows, resolved mixed-file
    matches, and the upper bound on unresolved mixed-file live rows. -/
def resolveFilteredBound (allPassLive mixedKnownMatches mixedUnresolvedMax : Nat) : CardBound :=
  CardBound.between (allPassLive + mixedKnownMatches)
    (allPassLive + mixedKnownMatches + mixedUnresolvedMax)

theorem resolveFilteredBound_resolved_exact (allPassLive mixedKnownMatches : Nat) :
    resolveFilteredBound allPassLive mixedKnownMatches 0 =
      CardBound.exact (allPassLive + mixedKnownMatches) := by
  simp [resolveFilteredBound, CardBound.between, CardBound.exact]

/-- Certified cardinality evidence on the primary output of a bound subplan. -/
structure IntermediateEvidence where
  subplan : MultiRoot
  bound : CardBound
  deriving Repr, DecidableEq

/-- Semantic satisfaction of an intermediate subplan cardinality bound. -/
def IntermediateEvidence.holds (ie : IntermediateEvidence) (db : DB) : Prop :=
  ∀ t, (ie.subplan.eval db).head? = some t → ie.bound.holds t

/-- Certified minimum join multiplicity constraint: every non-null key value in
    `childTable.childCol` matches at least `minMatches` rows in `parentTable.parentCol`. -/
structure MinMultiplicitySpec where
  childTable : String
  childCol : Nat
  parentTable : String
  parentCol : Nat
  minMatches : Nat
  deriving Repr, DecidableEq, Hashable

namespace MinMultiplicitySpec

/-- Semantic validity of a certified minimum join multiplicity constraint on `db`. -/
def holds (spec : MinMultiplicitySpec) (db : DB) : Prop :=
  ∀ r ∈ db spec.childTable, Row.atCol r spec.childCol ≠ .null →
    spec.minMatches ≤
      ((db spec.parentTable).filter fun s =>
        Row.atCol s spec.parentCol == Row.atCol r spec.childCol).length

end MinMultiplicitySpec

/-- Snapshot-scoped sparse evidence bundle carrying base-scan evidence, intermediate
    subplan bounds, catalog constraints, foreign keys, minimum join multiplicities,
    and opt-in exact-count gating. -/
structure EvidenceBundle where
  base : List BaseScanEvidence := []
  intermediate : List IntermediateEvidence := []
  constraints : TableConstraints := TableConstraints.none
  fks : Factorization.LeftJoinHistogram.ForeignKeys := Factorization.LeftJoinHistogram.ForeignKeys.none
  minMultiplicity : List MinMultiplicitySpec := []
  useExactCounts : Bool := false

namespace EvidenceBundle

/-- Empty evidence bundle, satisfied unconditionally by every database. -/
def empty : EvidenceBundle := {}

/-- Semantic validity of all evidence and constraints carried in the bundle on `db`. -/
def holds (ev : EvidenceBundle) (db : DB) : Prop :=
  (∀ b ∈ ev.base, b.holds db) ∧
  (∀ m ∈ ev.intermediate, m.holds db) ∧
  ev.constraints.holds db ∧
  ev.fks.holds db ∧
  (∀ mm ∈ ev.minMultiplicity, mm.holds db)

theorem fks_holds {ev : EvidenceBundle} {db : DB} (h : ev.holds db) :
    ev.fks.holds db :=
  h.2.2.2.1

theorem minMultiplicity_holds {ev : EvidenceBundle} {db : DB} (h : ev.holds db) :
    ∀ mm ∈ ev.minMultiplicity, mm.holds db :=
  h.2.2.2.2

/-- Sparse table bounds mapping only accepted base-scan entries in `ev.base`,
    leaving all other sources `CardBound.unknown`. -/
def toTableBounds (ev : EvidenceBundle) : TableBounds :=
  TableBounds.ofList (ev.base.filterMap fun b =>
    if b.isAccepted then some (b.source, b.effectiveBound) else none)

/-- Sparse exact row counts mapping only accepted base-scan entries with `exactCount = some n`. -/
def toExactRowCounts (ev : EvidenceBundle) : Factorization.LeftJoinHistogram.ExactRowCounts where
  rowCount name :=
    ev.base.findSome? fun b =>
      if b.source == name && b.isAccepted then b.exactCount else none

/-- Override `Stats.rows` for tables with a certified exact count in `ev`, preserving `s.rows`
    unchanged for all other tables. -/
def toStatsOverride (ev : EvidenceBundle) (s : Stats) : Stats :=
  { s with
    rows := fun name =>
      match ev.toExactRowCounts.rowCount name with
      | some n => n
      | none => s.rows name }

/-- Combine `ev.constraints` with the sparse base bounds from `ev.toTableBounds`. -/
def toTableConstraints (ev : EvidenceBundle) : TableConstraints :=
  { ev.constraints with
    bounds := fun name => (ev.constraints.bounds name).meet (ev.toTableBounds name) }

/-- Certified exact row count for `name`, checking `toExactRowCounts` first and falling back
    to exact bounds in `toTableBounds`. -/
def certifiedExactCount (ev : EvidenceBundle) (name : String) : Option Nat :=
  match ev.toExactRowCounts.rowCount name with
  | some n => some n
  | none => (ev.toTableBounds name).exact?

/-- All pinned snapshot bindings referenced by base-scan evidence in `ev`. -/
def dependencies (ev : EvidenceBundle) : List SnapshotBinding :=
  ev.base.map (·.binding)

/-- Verify that every base-scan entry in `ev.base` has a matching live snapshot binding
    agreeing on `tableUuid`, `snapshotId`, `schemaId`, `deleteFiles`, `equalityDeletes`,
    and `positionDeletes`. -/
def revalidates (ev : EvidenceBundle) (live : List SnapshotBinding) : Bool :=
  ev.base.all fun b => live.any fun l => b.binding.matchesLive l

theorem revalidates_eq_dependencies (ev : EvidenceBundle) (live : List SnapshotBinding) :
    ev.revalidates live = ev.dependencies.all fun d => live.any fun l => d.matchesLive l := by
  simp [revalidates, dependencies, List.all_map, Function.comp_def]

theorem revalidates_dependencies (ev : EvidenceBundle) :
    ev.revalidates ev.dependencies = true := by
  rw [revalidates_eq_dependencies]
  apply List.all_eq_true.mpr
  intro d hd
  exact List.any_eq_true.mpr ⟨d, hd, SnapshotBinding.matchesLive_refl d⟩

theorem empty_holds (db : DB) : EvidenceBundle.empty.holds db := by
  refine ⟨?_, ?_, TableConstraints.holds_none db,
    Factorization.LeftJoinHistogram.ForeignKeys.holds_none db, ?_⟩
  · intro _ h; cases h
  · intro _ h; cases h
  · intro _ h; cases h

theorem toTableBounds_holds {ev : EvidenceBundle} {db : DB} (h : ev.holds db) :
    ev.toTableBounds.holds db := by
  intro name
  unfold toTableBounds TableBounds.ofList
  cases hf :
      ((ev.base.filterMap fun b =>
          if b.isAccepted then some (b.source, b.effectiveBound) else none).find?
        fun e => e.1 == name) with
  | none =>
    simpa using CardBound.holds_unknown (db name)
  | some entry =>
    have hpred := List.find?_some hf
    have hmem := List.mem_of_find?_eq_some hf
    have hname : entry.1 = name := beq_iff_eq.mp hpred
    rcases List.mem_filterMap.mp hmem with ⟨b, hb, hsome⟩
    split at hsome
    · injection hsome with heq
      rw [← heq] at hname
      have hsrc : b.source = name := hname
      have hbound : entry.2 = b.effectiveBound := by
        rw [← heq]
      simpa [hbound, ← hsrc] using b.effectiveBound_holds (h.1 b hb)
    · cases hsome

theorem toExactRowCounts_holds {ev : EvidenceBundle} {db : DB} (h : ev.holds db) :
    ev.toExactRowCounts.holds db := by
  intro name n hrow
  unfold toExactRowCounts at hrow
  rcases List.findSome?_eq_some_iff.mp hrow with ⟨_, b, _, hb, hcond, _⟩
  have hmem : b ∈ ev.base := by
    rw [hb]
    exact List.mem_append_right _ (List.mem_cons_self ..)
  split at hcond
  · next hmatch =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
    have hsrc : b.source = name := hmatch.1
    rw [← hsrc]
    exact (h.1 b hmem).2 n hcond
  · cases hcond

theorem toTableConstraints_holds {ev : EvidenceBundle} {db : DB} (h : ev.holds db) :
    ev.toTableConstraints.holds db := by
  refine ⟨fun name => CardBound.holds_meet (h.2.2.1.1 name) (ev.toTableBounds_holds h name),
    h.2.2.1.2.1, h.2.2.1.2.2.1, h.2.2.1.2.2.2⟩

theorem certifiedExactCount_holds {ev : EvidenceBundle} {db : DB} (h : ev.holds db)
    {name : String} {n : Nat} (hc : ev.certifiedExactCount name = some n) :
    (db name).length = n := by
  unfold certifiedExactCount at hc
  cases he : ev.toExactRowCounts.rowCount name with
  | some m =>
    rw [he] at hc
    injection hc with hmn
    rw [← hmn]
    exact ev.toExactRowCounts_holds h name m he
  | none =>
    rw [he] at hc
    exact CardBound.length_eq_of_exact? hc (ev.toTableBounds_holds h name)

theorem toStatsOverride_preserves_absent (ev : EvidenceBundle) (s : Stats) (name : String)
    (hnone : ev.toExactRowCounts.rowCount name = none) :
    (ev.toStatsOverride s).rows name = s.rows name := by
  simp [toStatsOverride, hnone]

theorem toStatsOverride_uses_exact (ev : EvidenceBundle) (s : Stats) (name : String) (n : Nat)
    (hsome : ev.toExactRowCounts.rowCount name = some n) :
    (ev.toStatsOverride s).rows name = n := by
  simp [toStatsOverride, hsome]

end EvidenceBundle

end SummonDB
