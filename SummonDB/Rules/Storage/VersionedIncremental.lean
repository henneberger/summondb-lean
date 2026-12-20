import SummonDB.IR
import SummonDB.Semantics.CellOrder
import SummonDB.Semantics.NullLaws
import SummonDB.Stream.Updates.Filter
import SummonDB.Stream.Updates.Join
import SummonDB.Rules.Materialization.SnapshotSetOp
import SummonDB.Statistics.Changes

namespace SummonDB.Rules.Storage.VersionedIncremental
open SummonDB.DAG
open SummonDB.Stream
open SummonDB.Statistics
open SummonDB.Rules.Materialization

/-!
# Certified Versioned and Incremental Relation Transformations (#33–#39)

This module implements and certifies seven storage- and version-aware incremental
relation transformations, reusing `SummonDB.IR`, `SummonDB.Stream.Updates.*`,
`SummonDB.Rules.Materialization.SnapshotSetOp`, and `SummonDB.Statistics.Changes`:

- **#33 Snapshot difference planning**: Choose between direct delta-log consolidation
  and full snapshot differencing using overlap/size statistics.
- **#34 Stale materialization compensation**: Bring stale materialized filter and
  inner-join views up to date via signed delta compensation (including bilinear join
  cross terms) instead of full recomputation.
- **#35 Unchanged subdivision reuse**: Reuse cached derived outputs for subdivisions
  whose `(id, version)` signature is unchanged, measuring reuse via `unchangedRatio`.
- **#36 Selective recomputation**: Choose among skip, incremental maintenance, and
  full recomputation based on `Changes` statistics and filtered-delta sparsity,
  and skip untouched subdivisions.
- **#37 Version-aware common subexpression elimination**: Share identical or
  version-equivalent DAG subexpressions over `Node.snapshot` while strictly refusing
  to merge distinct `asOf` timestamps.
- **#38 Append-only specialization**: Specialize non-negative (insert-only) deltas
  to unconditional applicability, direct table append without compaction/retraction,
  and retraction-free inner joins.
- **#39 Visibility-aware predicate pushdown**: Eliminate filters that contradict a
  `Node.snapshot` visibility window `[start ≤ asOf < stop]` and push surviving
  predicates beneath visibility filtering with exact order and schema preservation.
-/

/-! ## Helper Lemmas for List / Graph Validity and Schemas -/

private theorem prior_valid_refs_lt :
    ∀ (g : Graph) (k : Nat), valid g = true → k < g.length →
      (prior g k).refs.all (· < g.length) = true
  | [], _, _, hk => by cases hk
  | _ :: g, 0, hv, _ => by
    simp only [valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hv
    simp only [prior, Node.shift, Node.refs_map, List.all_map, List.all_eq_true,
      Function.comp_apply, decide_eq_true_eq]
    intro i hi
    exact Nat.succ_lt_succ (hv.1 i hi)
  | _ :: g, k + 1, hv, hk => by
    simp only [valid, Bool.and_eq_true] at hv
    have ih := prior_valid_refs_lt g k hv.2 (Nat.lt_of_succ_lt_succ hk)
    simp only [prior, Node.shift, Node.refs_map, List.all_map, List.all_eq_true,
      Function.comp_apply, decide_eq_true_eq] at ih ⊢
    intro i hi
    exact Nat.succ_lt_succ (ih i hi)

private theorem prior_schema_lt (src : Schemas) :
    ∀ (g : Graph) (k : Nat), k < g.length →
      (prior g k).schema src (DAG.read (tabulate (Node.schema src) g)) =
        DAG.read (tabulate (Node.schema src) g) k
  | [], _, hk => by cases hk
  | _ :: g, 0, _ => by
    simp only [prior, Node.shift, node_schema_mapRefs, tabulate, DAG.read,
      List.getElem?_cons_zero, Option.getD_some]
    rfl
  | _ :: g, k + 1, hk => by
    simp only [prior, Node.shift, node_schema_mapRefs, tabulate, read_cons]
    exact prior_schema_lt src g k (Nat.lt_of_succ_lt_succ hk)

private theorem snapshot_schema_eq_input (src : Schemas) (get : Nat → Option Schema)
    (a b : Nat) (t : Cell) (k : Nat)
    (h : ((Node.snapshot a b t k).schema src get).isSome = true) :
    get k = (Node.snapshot a b t k).schema src get := by
  cases hsk : get k with
  | none => simp [Node.schema, hsk] at h
  | some s =>
    cases hsa : s[a]? with
    | none => simp [Node.schema, hsk, hsa] at h
    | some ty =>
      simp only [Node.schema, hsk, hsa, Option.bind_some, bind, Option.bind] at h ⊢
      by_cases hg : (ty.ordered && ty.accepts t && (s[b]? == some ty) && (t != .null)) = true
      · simp [guard, hg]
      · simp [guard, hg] at h

private theorem filter_schema_eq_input (src : Schemas) (get : Nat → Option Schema)
    (p : Pred) (k : Nat)
    (h : ((Node.filter p k).schema src get).isSome = true) :
    get k = (Node.filter p k).schema src get := by
  cases hsk : get k with
  | none => simp [Node.schema, hsk] at h
  | some s =>
    simp only [Node.schema, hsk, Option.bind_some, bind, Option.bind] at h ⊢
    by_cases hv : p.validFor s = true
    · simp [guard, hv]
    · simp [guard, hv] at h

/-! ## #33 Snapshot Difference Planning -/

/-- Execution plan for computing the signed delta between two committed snapshots. -/
inductive SnapshotDiffPlan where
  /-- Consolidate a recorded delta log directly without rescanning both snapshots. -/
  | deltaLog (consolidated : Delta)
  /-- Compute the difference directly from the two snapshot states. -/
  | fullDiff (diff : Delta)
  deriving Repr, DecidableEq

namespace SnapshotDiffPlan

/-- Extract the planned signed delta. -/
def delta : SnapshotDiffPlan → Delta
  | .deltaLog d => d
  | .fullDiff d => d

end SnapshotDiffPlan

/-- Direct signed delta from snapshot `s₁` to snapshot `s₂`. -/
def snapshotDirectDiff (s₁ s₂ : Snapshot) : Delta :=
  Delta.compact (s₂.entries ++ Delta.neg s₁.entries)

/-- Choose between delta-log consolidation and full snapshot differencing.
Uses `snapshotOverlap` and log size relative to snapshot size to guide plan selection. -/
def planSnapshotDiff (s₁ s₂ : Snapshot) (log : Option (List Delta)) : SnapshotDiffPlan :=
  match log with
  | some ds =>
    let flat := ds.flatten
    let overlap := snapshotOverlap s₁.entries s₂.entries
    if flat.length ≤ s₁.entries.length + s₂.entries.length - overlap then
      .deltaLog (Delta.compact flat)
    else
      .fullDiff (snapshotDirectDiff s₁ s₂)
  | none =>
    .fullDiff (snapshotDirectDiff s₁ s₂)

/-- Exact weight formula for `snapshotDirectDiff`. -/
@[simp] theorem weight_snapshotDirectDiff (s₁ s₂ : Snapshot) (r : Row) :
    Delta.weight (snapshotDirectDiff s₁ s₂) r = s₂.weight r - s₁.weight r := by
  simp [snapshotDirectDiff, Snapshot.weight, Int.sub_eq_add_neg]

/-- `snapshotDirectDiff s₁ s₂` matches `Delta.diffTable s₁.toTable s₂.toTable` on valid snapshots. -/
theorem snapshotDirectDiff_equiv_diffTable {s₁ s₂ : Snapshot}
    (h₁ : s₁.Valid) (h₂ : s₂.Valid) :
    Delta.Equiv (snapshotDirectDiff s₁ s₂) (Delta.diffTable s₁.toTable s₂.toTable) := by
  intro r
  rw [weight_snapshotDirectDiff, Delta.weight_diffTable,
    Snapshot.count_toTable h₁ r, Snapshot.count_toTable h₂ r]

/-- If a delta log transitions `s₁` to `s₂`, its compacted flatten has exact diff weights. -/
theorem snapshotDiff_fromLog_weight {s₁ s₂ : Snapshot} {ds : List Delta}
    (hlog : (s₁.apply ds.flatten).Equiv s₂) (r : Row) :
    Delta.weight (Delta.compact ds.flatten) r = s₂.weight r - s₁.weight r := by
  have hr := hlog r
  simp only [Snapshot.weight_apply] at hr
  rw [Delta.weight_compact]
  omega

/-- If a delta log transitions `s₁` to `s₂`, its compacted flatten is weight-equivalent to
`Delta.diffTable s₁.toTable s₂.toTable`. -/
theorem snapshotDiff_fromLog_equiv {s₁ s₂ : Snapshot} {ds : List Delta}
    (h₁ : s₁.Valid) (h₂ : s₂.Valid)
    (hlog : (s₁.apply ds.flatten).Equiv s₂) :
    Delta.Equiv (Delta.compact ds.flatten) (Delta.diffTable s₁.toTable s₂.toTable) := by
  intro r
  rw [snapshotDiff_fromLog_weight hlog r, Delta.weight_diffTable,
    Snapshot.count_toTable h₁ r, Snapshot.count_toTable h₂ r]

/-- **Soundness of #33 (Exact Diff Weights)**:
Regardless of which branch `planSnapshotDiff` selects, the resulting delta has exact
pointwise difference weights `s₂.weight r - s₁.weight r`. -/
theorem planSnapshotDiff_weight_exact {s₁ s₂ : Snapshot} {log : Option (List Delta)}
    (hlog : ∀ ds, log = some ds → (s₁.apply ds.flatten).Equiv s₂) (r : Row) :
    Delta.weight (planSnapshotDiff s₁ s₂ log).delta r = s₂.weight r - s₁.weight r := by
  cases log with
  | none =>
    simp [planSnapshotDiff, SnapshotDiffPlan.delta]
  | some ds =>
    simp only [planSnapshotDiff]
    split
    · exact snapshotDiff_fromLog_weight (hlog ds rfl) r
    · simp [SnapshotDiffPlan.delta]

/-- **Soundness of #33 (Snapshot Equivalence)**:
Applying the planned difference delta to `s₁` yields a snapshot equivalent to `s₂`. -/
theorem planSnapshotDiff_apply_equiv {s₁ s₂ : Snapshot} {log : Option (List Delta)}
    (hlog : ∀ ds, log = some ds → (s₁.apply ds.flatten).Equiv s₂) :
    (s₁.apply (planSnapshotDiff s₁ s₂ log).delta).Equiv s₂ := by
  intro r
  rw [Snapshot.weight_apply, planSnapshotDiff_weight_exact hlog r]
  omega

/-- **Soundness of #33 (Bag Materialization)**:
Applying the planned difference delta to `s₁` produces a valid snapshot whose table
is bag-equivalent (`List.Perm`) to `s₂.toTable`. -/
theorem planSnapshotDiff_apply_perm {s₁ s₂ : Snapshot} {log : Option (List Delta)}
    (h₂ : s₂.Valid)
    (hlog : ∀ ds, log = some ds → (s₁.apply ds.flatten).Equiv s₂) :
    (s₁.apply (planSnapshotDiff s₁ s₂ log).delta).toTable.Perm s₂.toTable := by
  have heq := planSnapshotDiff_apply_equiv hlog
  have happ : (planSnapshotDiff s₁ s₂ log).delta.Applicable s₁ := by
    intro r
    have hr := heq r
    rw [Snapshot.weight_apply] at hr
    rw [hr]
    exact h₂.2 r
  exact (Snapshot.toTable_perm_iff_equiv (Snapshot.apply_valid happ) h₂).mpr heq

/-- Filtered snapshot difference: filtering the planned diff yields the exact difference
between `s₁.filter p` and `s₂.filter p`. -/
theorem planSnapshotDiff_filter_weight {s₁ s₂ : Snapshot} {log : Option (List Delta)}
    (p : Pred)
    (hlog : ∀ ds, log = some ds → (s₁.apply ds.flatten).Equiv s₂) (r : Row) :
    Delta.weight (Delta.filterPred p (planSnapshotDiff s₁ s₂ log).delta) r =
      (s₂.filter p).weight r - (s₁.filter p).weight r := by
  rw [Delta.weight_filterPred, planSnapshotDiff_weight_exact hlog r,
    Snapshot.weight_filter, Snapshot.weight_filter]
  cases test p r <;> simp

/-! ## #34 Stale Materialization Compensation -/

/-- Compensate a stale base snapshot materialization `mv` with delta `d`. -/
def compensateBase (mv : Snapshot) (d : Delta) : Snapshot :=
  mv.apply d

/-- Compensate a stale filtered materialization `mv` (representing `s₀.filter p`)
using the base delta `d`. -/
def compensateFilter (mv : Snapshot) (p : Pred) (d : Delta) : Snapshot :=
  mv.apply (Delta.filterPred p d)

/-- Compensate a stale inner-join materialization `mv` (representing `Snapshot.join p sL sR`)
using simultaneous base deltas `dL` and `dR` via DBSP's bilinear `Delta.joinDelta`. -/
def compensateJoin (mv : Snapshot) (p : Pred) (sL sR : Snapshot) (dL dR : Delta) : Snapshot :=
  mv.apply (Delta.joinDelta p sL sR dL dR)

/-- Plan for refreshing a stale filtered materialization. -/
inductive CompensationPlan where
  | reuseFresh
  | compensate (delta : Delta)
  | recompute
  deriving Repr, DecidableEq

/-- Choose between reusing a fresh view, compensating with `Delta.filterPred p d`, or
falling back to full recomputation when the delta is larger than the base snapshot. -/
def planFilterCompensation (base : Snapshot) (p : Pred) (d : Delta) : CompensationPlan :=
  let fd := Delta.filterPred p d
  if fd.isEmpty then .reuseFresh
  else if fd.length ≤ base.entries.length then .compensate fd
  else .recompute

/-- Execute a `CompensationPlan` against base snapshot `s₀`, stale view `mv`, predicate `p`,
and base delta `d`. -/
def execCompensationPlan (plan : CompensationPlan) (s₀ mv : Snapshot) (p : Pred) (d : Delta) :
    Snapshot :=
  match plan with
  | .reuseFresh => mv
  | .compensate fd => mv.apply fd
  | .recompute => (s₀.apply d).filter p

/-- **Soundness of #34 (Base Compensation)**:
Compensating a stale base view `mv ≡ s₀` with `d` produces `s₀.apply d`. -/
theorem compensateBase_sound {s₀ mv : Snapshot} {d : Delta}
    (hmv : mv.Equiv s₀) :
    (compensateBase mv d).Equiv (s₀.apply d) := by
  intro r
  simp [compensateBase, hmv r]

/-- **Soundness of #34 (Filter Compensation — Snapshot Equivalence & Validity)**:
Compensating a stale filtered view `mv ≡ s₀.filter p` with `d` produces a valid snapshot
equivalent to `(s₀.apply d).filter p`. -/
theorem compensateFilter_sound {s₀ mv : Snapshot} {p : Pred} {d : Delta}
    (hmv : mv.Equiv (s₀.filter p)) (hd : d.Applicable s₀) :
    (compensateFilter mv p d).Valid ∧
      (compensateFilter mv p d).Equiv ((s₀.apply d).filter p) := by
  have happ : (Delta.filterPred p d).Applicable mv := by
    intro r
    rw [hmv r]
    exact Delta.applicable_filterPred p hd r
  refine ⟨Snapshot.apply_valid happ, ?_⟩
  intro r
  have hlin := (Snapshot.filter_apply_equiv p s₀ d r).symm
  rw [Snapshot.weight_apply] at hlin
  simpa [compensateFilter, Snapshot.weight_apply, hmv r] using hlin

/-- **Soundness of #34 (Filter Compensation — Bag Materialization)**:
Compensating `mv` and materializing matches batch `Table.filter (test p)` on `s₀.apply d`. -/
theorem compensateFilter_perm {s₀ mv : Snapshot} {p : Pred} {d : Delta}
    (hmv : mv.Equiv (s₀.filter p)) (hd : d.Applicable s₀) :
    (compensateFilter mv p d).toTable.Perm ((s₀.apply d).toTable.filter (test p)) := by
  have ⟨hval, heq⟩ := compensateFilter_sound hmv hd
  have hval' := Snapshot.valid_filter p (Snapshot.apply_valid hd)
  exact ((Snapshot.toTable_perm_iff_equiv hval hval').mpr heq).trans
    (Snapshot.toTable_filter_perm p (Snapshot.apply_valid hd))

/-- Multi-step compensation across a list of deltas agrees with single-step compensation
on `ds.flatten`. -/
theorem compensateFilter_multiStep_equiv (mv : Snapshot) (p : Pred) (ds : List Delta) :
    (ds.foldl (fun acc d => compensateFilter acc p d) mv).Equiv
      (compensateFilter mv p ds.flatten) := by
  induction ds generalizing mv with
  | nil =>
    intro r
    simp [compensateFilter, Delta.filterPred]
  | cons d rest ih =>
    intro r
    simp only [List.foldl_cons, List.flatten_cons]
    have h1 := ih (compensateFilter mv p d) r
    rw [h1]
    simp only [compensateFilter, Snapshot.weight_apply, Delta.weight_filterPred, Delta.weight_append]
    cases test p r <;> simp [Int.add_assoc]

/-- **Soundness of #34 (Bilinear Inner-Join Compensation — Snapshot Equivalence & Validity)**:
Compensating a stale inner-join view `mv ≡ Snapshot.join p sL sR` using `Delta.joinDelta`
(which includes the cross term `dL ⋈_p dR`) yields a valid snapshot equivalent to
`Snapshot.join p (sL.apply dL) (sR.apply dR)`. -/
theorem compensateJoin_sound {sL sR mv : Snapshot} {p : Pred} {dL dR : Delta}
    (hmv : mv.Equiv (Snapshot.join p sL sR))
    (hL : dL.Applicable sL) (hR : dR.Applicable sR) :
    (compensateJoin mv p sL sR dL dR).Valid ∧
      (compensateJoin mv p sL sR dL dR).Equiv (Snapshot.join p (sL.apply dL) (sR.apply dR)) := by
  have happ : (Delta.joinDelta p sL sR dL dR).Applicable mv := by
    intro r
    rw [hmv r]
    exact Snapshot.applicable_joinDelta p hL hR r
  refine ⟨Snapshot.apply_valid happ, ?_⟩
  intro r
  have hbi := (Snapshot.join_apply_equiv p sL sR dL dR r).symm
  rw [Snapshot.weight_apply] at hbi
  simpa [compensateJoin, Snapshot.weight_apply, hmv r] using hbi

/-- **Soundness of #34 (Bilinear Inner-Join Compensation — Bag Materialization)**:
Compensating a stale inner-join view matches batch `joinRows .inner p` on the updated tables. -/
theorem compensateJoin_perm {sL sR mv : Snapshot} {p : Pred} {dL dR : Delta}
    (hmv : mv.Equiv (Snapshot.join p sL sR))
    (hL : dL.Applicable sL) (hR : dR.Applicable sR) :
    (compensateJoin mv p sL sR dL dR).toTable.Perm
      (joinRows .inner p (sL.apply dL).toTable (sR.apply dR).toTable) := by
  have ⟨hval, heq⟩ := compensateJoin_sound hmv hL hR
  have hval' := Snapshot.valid_join p (Snapshot.apply_valid hL) (Snapshot.apply_valid hR)
  exact ((Snapshot.toTable_perm_iff_equiv hval hval').mpr heq).trans
    (Snapshot.toTable_join_perm p (Snapshot.apply_valid hL) (Snapshot.apply_valid hR))

/-- **Soundness of #34 (Planned Filter Compensation)**:
Whichever strategy `planFilterCompensation` chooses (`reuseFresh`, `compensate`, or `recompute`),
executing it produces a valid snapshot equivalent to `(s₀.apply d).filter p`. -/
theorem planFilterCompensation_sound {s₀ mv : Snapshot} {p : Pred} {d : Delta}
    (hmvVal : mv.Valid) (hmv : mv.Equiv (s₀.filter p)) (hd : d.Applicable s₀) :
    (execCompensationPlan (planFilterCompensation s₀ p d) s₀ mv p d).Valid ∧
      (execCompensationPlan (planFilterCompensation s₀ p d) s₀ mv p d).Equiv
        ((s₀.apply d).filter p) := by
  unfold planFilterCompensation
  dsimp only
  split
  · next hempty =>
    have hnil : Delta.filterPred p d = [] := List.isEmpty_iff.mp hempty
    refine ⟨hmvVal, ?_⟩
    intro r
    have hlin := (Snapshot.filter_apply_equiv p s₀ d r).symm
    rw [Snapshot.weight_apply, hnil, Delta.weight_nil, Int.add_zero] at hlin
    simpa [execCompensationPlan, hmv r] using hlin
  · split
    · exact compensateFilter_sound hmv hd
    · exact ⟨Snapshot.valid_filter p (Snapshot.apply_valid hd), fun _ => rfl⟩

theorem planFilterCompensation_perm {s₀ mv : Snapshot} {p : Pred} {d : Delta}
    (hmvVal : mv.Valid) (hmv : mv.Equiv (s₀.filter p)) (hd : d.Applicable s₀) :
    (execCompensationPlan (planFilterCompensation s₀ p d) s₀ mv p d).toTable.Perm
      ((s₀.apply d).toTable.filter (test p)) := by
  have ⟨hval, heq⟩ := planFilterCompensation_sound hmvVal hmv hd
  have hval' := Snapshot.valid_filter p (Snapshot.apply_valid hd)
  exact ((Snapshot.toTable_perm_iff_equiv hval hval').mpr heq).trans
    (Snapshot.toTable_filter_perm p (Snapshot.apply_valid hd))

/-! ## #35 Unchanged Subdivision Reuse -/

/-- A versioned storage subdivision (partition / row group / fragment) with its snapshot. -/
structure Subdivision where
  id : String
  version : Nat
  snapshot : Snapshot
  deriving Repr, DecidableEq

/-- Signature `(id, version)` list compatible with `SummonDB.Statistics.unchangedRatio`. -/
def Subdivision.signature (parts : List Subdivision) : List (String × Nat) :=
  parts.map fun s => (s.id, s.version)

/-- Fraction of subdivisions unchanged between `before` and `after`, reusing
`SummonDB.Statistics.unchangedRatio`. -/
def subdivisionUnchangedRatio (before after : List Subdivision) : Option ℚ :=
  unchangedRatio (Subdivision.signature before) (Subdivision.signature after)

/-- Merge a list of subdivision snapshots into a single canonical snapshot. -/
def mergeSubdivisions (parts : List Snapshot) : Snapshot :=
  ⟨Delta.compact (parts.flatMap (·.entries))⟩

/-- Exact pointwise weight of `mergeSubdivisions`. -/
theorem weight_mergeSubdivisions (parts : List Snapshot) (r : Row) :
    (mergeSubdivisions parts).weight r = (parts.map fun s => s.weight r).sum := by
  unfold mergeSubdivisions Snapshot.weight
  rw [Delta.weight_compact]
  induction parts with
  | nil => rfl
  | cons s rest ih =>
    simp [List.flatMap_cons, Delta.weight_append, ih]

/-- Merging valid subdivision snapshots always yields a valid snapshot. -/
theorem valid_mergeSubdivisions {parts : List Snapshot} (hval : ∀ s ∈ parts, s.Valid) :
    (mergeSubdivisions parts).Valid := by
  refine ⟨Delta.canonical_compact _, fun r => ?_⟩
  rw [weight_mergeSubdivisions]
  induction parts with
  | nil => simp
  | cons s rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have hs := (hval s (List.mem_cons_self ..)).2 r
    have hrest := ih (fun x hx => hval x (List.mem_cons_of_mem s hx))
    omega

/-- Filtering commutes with merging subdivisions. -/
theorem mergeSubdivisions_filter_equiv (p : Pred) (parts : List Snapshot) :
    ((mergeSubdivisions parts).filter p).Equiv
      (mergeSubdivisions (parts.map (Snapshot.filter p))) := by
  intro r
  rw [Snapshot.weight_filter, weight_mergeSubdivisions, weight_mergeSubdivisions]
  induction parts with
  | nil => simp
  | cons s rest ih =>
    simp only [List.map_cons, List.sum_cons, Snapshot.weight_filter]
    cases hp : test p r <;> simp [hp] at ih ⊢ <;> omega

/-- Paired old/new subdivision along with the cached derived output for the old version. -/
structure SubdivisionTransition where
  old : Subdivision
  new : Subdivision
  cachedOut : Snapshot
  deriving Repr, DecidableEq

/-- A transition is version-consistent when matching `(id, version)` guarantees
snapshot equivalence and `cachedOut` matches the filtered old subdivision. -/
def SubdivisionTransition.Consistent (p : Pred) (t : SubdivisionTransition) : Prop :=
  t.new.snapshot.Valid ∧
  (t.old.id = t.new.id ∧ t.old.version = t.new.version → t.old.snapshot.Equiv t.new.snapshot) ∧
  t.cachedOut.Equiv (t.old.snapshot.filter p)

/-- Reuse cached outputs for unchanged subdivisions (`id` and `version` match),
recomputing only changed subdivisions. -/
def reuseUnchangedFilter (p : Pred) (ts : List SubdivisionTransition) : Snapshot :=
  mergeSubdivisions (ts.map fun t =>
    if t.old.id == t.new.id && t.old.version == t.new.version then
      t.cachedOut
    else
      t.new.snapshot.filter p)

/-- Count of subdivisions actually recomputed by `reuseUnchangedFilter`. -/
def recomputeCount (ts : List SubdivisionTransition) : Nat :=
  (ts.filter fun t => !(t.old.id == t.new.id && t.old.version == t.new.version)).length

/-- **Soundness of #35 (Snapshot Equivalence)**:
Reusing cached outputs for unchanged subdivisions produces a snapshot equivalent to
filtering the merged new subdivisions from scratch. -/
theorem reuseUnchangedFilter_sound (p : Pred) {ts : List SubdivisionTransition}
    (hcons : ∀ t ∈ ts, t.Consistent p) :
    (reuseUnchangedFilter p ts).Equiv
      ((mergeSubdivisions (ts.map fun t => t.new.snapshot)).filter p) := by
  intro r
  rw [mergeSubdivisions_filter_equiv p]
  unfold reuseUnchangedFilter
  rw [weight_mergeSubdivisions, weight_mergeSubdivisions]
  congr 1
  simp only [List.map_map]
  apply List.map_congr_left
  intro t ht
  have ⟨_, hver, hcache⟩ := hcons t ht
  simp only [Function.comp_apply]
  split
  · next hsame =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hsame
    rw [hcache r, Snapshot.weight_filter, Snapshot.weight_filter, hver hsame r]
  · rfl

/-- **Soundness of #35 (Validity & Bag Materialization)**:
`reuseUnchangedFilter` yields a valid snapshot whose materialized table is bag-equivalent
to batch filtering the merged new subdivisions. -/
theorem reuseUnchangedFilter_perm (p : Pred) {ts : List SubdivisionTransition}
    (hcons : ∀ t ∈ ts, t.Consistent p) :
    (reuseUnchangedFilter p ts).Valid ∧
      (reuseUnchangedFilter p ts).toTable.Perm
        ((mergeSubdivisions (ts.map fun t => t.new.snapshot)).toTable.filter (test p)) := by
  have hnewVal : (mergeSubdivisions (ts.map fun t => t.new.snapshot)).Valid := by
    apply valid_mergeSubdivisions
    intro s hs
    rw [List.mem_map] at hs
    rcases hs with ⟨t, ht, rfl⟩
    exact (hcons t ht).1
  have hfiltVal := Snapshot.valid_filter p hnewVal
  have heq := reuseUnchangedFilter_sound p hcons
  have hresVal : (reuseUnchangedFilter p ts).Valid := by
    refine ⟨Delta.canonical_compact _, fun r => ?_⟩
    rw [heq r]
    exact hfiltVal.2 r
  refine ⟨hresVal, ?_⟩
  exact ((Snapshot.toTable_perm_iff_equiv hresVal hfiltVal).mpr heq).trans
    (Snapshot.toTable_filter_perm p hnewVal)

/-- When every subdivision keeps the same `(id, version)`, zero subdivisions are recomputed. -/
theorem reuseUnchangedFilter_all_unchanged_recomputeCount_zero
    {ts : List SubdivisionTransition}
    (hall : ∀ t ∈ ts, t.old.id = t.new.id ∧ t.old.version = t.new.version) :
    recomputeCount ts = 0 := by
  unfold recomputeCount
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro t ht
  have ⟨hid, hver⟩ := hall t ht
  simp [hid, hver]

/-! ## #36 Selective Recomputation -/

/-- Execution strategy chosen for updating a derived view on an incoming delta. -/
inductive RecomputeStrategy where
  /-- Delta has no effect on the derived view; skip all work. -/
  | skip
  /-- Apply only the filtered delta incrementally to the existing view. -/
  | incremental
  /-- Recompute the view from scratch over the updated base snapshot. -/
  | fullRecompute
  deriving Repr, DecidableEq

/-- Select a recomputation strategy using `SummonDB.Statistics.Changes` (`maintenance` cost)
and the filtered delta sparsity. -/
def chooseRecomputeStrategy (stats : Changes) (baseSize : Nat) (p : Pred) (d : Delta) :
    RecomputeStrategy :=
  if (Delta.filterPred p d).isEmpty then
    .skip
  else if stats.maintenance < baseSize then
    .incremental
  else
    .fullRecompute

/-- Execute the chosen recomputation strategy. -/
def execRecomputeStrategy (strat : RecomputeStrategy)
    (s view : Snapshot) (p : Pred) (d : Delta) : Snapshot :=
  match strat with
  | .skip => view
  | .incremental => view.apply (Delta.filterPred p d)
  | .fullRecompute => (s.apply d).filter p

/-- **Soundness of #36 (Single-Relation Selective Recomputation)**:
Executing the strategy chosen by `chooseRecomputeStrategy` always yields a valid snapshot
equivalent to `(s.apply d).filter p` and bag-equal to batch filtering. -/
theorem execRecomputeStrategy_sound (stats : Changes) (baseSize : Nat)
    {s view : Snapshot} {p : Pred} {d : Delta}
    (hviewVal : view.Valid) (hview : view.Equiv (s.filter p)) (hd : d.Applicable s) :
    (execRecomputeStrategy (chooseRecomputeStrategy stats baseSize p d) s view p d).Valid ∧
      (execRecomputeStrategy (chooseRecomputeStrategy stats baseSize p d) s view p d).Equiv
        ((s.apply d).filter p) := by
  unfold chooseRecomputeStrategy
  split
  · next hempty =>
    have hnil : Delta.filterPred p d = [] := List.isEmpty_iff.mp hempty
    refine ⟨hviewVal, ?_⟩
    intro r
    have hlin := (Snapshot.filter_apply_equiv p s d r).symm
    rw [Snapshot.weight_apply, hnil, Delta.weight_nil, Int.add_zero] at hlin
    simpa [execRecomputeStrategy, hview r] using hlin
  · split
    · exact compensateFilter_sound hview hd
    · exact ⟨Snapshot.valid_filter p (Snapshot.apply_valid hd), fun _ => rfl⟩

theorem execRecomputeStrategy_perm (stats : Changes) (baseSize : Nat)
    {s view : Snapshot} {p : Pred} {d : Delta}
    (hviewVal : view.Valid) (hview : view.Equiv (s.filter p)) (hd : d.Applicable s) :
    (execRecomputeStrategy (chooseRecomputeStrategy stats baseSize p d) s view p d).toTable.Perm
      ((s.apply d).toTable.filter (test p)) := by
  have ⟨hval, heq⟩ := execRecomputeStrategy_sound stats baseSize hviewVal hview hd
  have hval' := Snapshot.valid_filter p (Snapshot.apply_valid hd)
  exact ((Snapshot.toTable_perm_iff_equiv hval hval').mpr heq).trans
    (Snapshot.toTable_filter_perm p (Snapshot.apply_valid hd))

/-- Per-subdivision update item pairing a base subdivision, its cached filtered view,
and its incoming delta. -/
structure SubdivisionUpdate where
  base : Snapshot
  view : Snapshot
  delta : Delta
  deriving Repr, DecidableEq

/-- Selectively recompute only subdivisions whose filtered delta is non-empty,
skipping all unaffected subdivisions. -/
def selectiveRecomputeSubdivisions (p : Pred) (updates : List SubdivisionUpdate) : Snapshot :=
  mergeSubdivisions (updates.map fun u =>
    let fd := Delta.filterPred p u.delta
    if fd.isEmpty then u.view else u.view.apply fd)

/-- **Soundness of #36 (Subdivision-Level Selective Recomputation)**:
Skipping subdivisions with empty filtered deltas yields the exact same merged snapshot
as applying every subdivision's delta and filtering the merged result. -/
theorem selectiveRecomputeSubdivisions_sound (p : Pred) {updates : List SubdivisionUpdate}
    (hviews : ∀ u ∈ updates, u.view.Equiv (u.base.filter p)) :
    (selectiveRecomputeSubdivisions p updates).Equiv
      ((mergeSubdivisions (updates.map fun u => u.base.apply u.delta)).filter p) := by
  intro r
  rw [mergeSubdivisions_filter_equiv p]
  unfold selectiveRecomputeSubdivisions
  rw [weight_mergeSubdivisions, weight_mergeSubdivisions]
  congr 1
  simp only [List.map_map]
  apply List.map_congr_left
  intro u hu
  have hv := hviews u hu
  simp only [Function.comp_apply]
  have hlin := (Snapshot.filter_apply_equiv p u.base u.delta r).symm
  rw [Snapshot.weight_apply] at hlin
  split
  · next hempty =>
    have hnil : Delta.filterPred p u.delta = [] := List.isEmpty_iff.mp hempty
    rw [hnil, Delta.weight_nil, Int.add_zero] at hlin
    rw [hv r, hlin]
  · rw [Snapshot.weight_apply, hv r, hlin]

theorem selectiveRecomputeSubdivisions_perm (p : Pred) {updates : List SubdivisionUpdate}
    (hviews : ∀ u ∈ updates, u.view.Equiv (u.base.filter p))
    (happ : ∀ u ∈ updates, u.delta.Applicable u.base) :
    (selectiveRecomputeSubdivisions p updates).Valid ∧
      (selectiveRecomputeSubdivisions p updates).toTable.Perm
        ((mergeSubdivisions (updates.map fun u => u.base.apply u.delta)).toTable.filter (test p)) := by
  have hbaseVal : (mergeSubdivisions (updates.map fun u => u.base.apply u.delta)).Valid := by
    apply valid_mergeSubdivisions
    intro s hs
    rw [List.mem_map] at hs
    rcases hs with ⟨u, hu, rfl⟩
    exact Snapshot.apply_valid (happ u hu)
  have hfiltVal := Snapshot.valid_filter p hbaseVal
  have heq := selectiveRecomputeSubdivisions_sound p hviews
  have hresVal : (selectiveRecomputeSubdivisions p updates).Valid := by
    refine ⟨Delta.canonical_compact _, fun r => ?_⟩
    rw [heq r]
    exact hfiltVal.2 r
  refine ⟨hresVal, ?_⟩
  exact ((Snapshot.toTable_perm_iff_equiv hresVal hfiltVal).mpr heq).trans
    (Snapshot.toTable_filter_perm p hbaseVal)

/-! ## #37 Version-Aware Common Subexpression Elimination -/

/-- Check whether two graph references `i` and `j` denote the exact same versioned input:
either syntactically identical (`i == j`) or both resolve to identical `Node.snapshot`
definitions `(a, b, asOf, inner)`. Distinct `asOf` versions return `false`. -/
def sameVersionedRef (g : Graph) (i j : Nat) : Bool :=
  if i == j then true
  else
    match prior g i, prior g j with
    | .snapshot a₁ b₁ t₁ k₁, .snapshot a₂ b₂ t₂ k₂ =>
      a₁ == a₂ && b₁ == b₂ && t₁ == t₂ && k₁ == k₂
    | _, _ => false

theorem sameVersionedRef_sound (db : DB) (g : Graph) (i j : Nat)
    (h : sameVersionedRef g i j = true) :
    DAG.read (tables db g) i = DAG.read (tables db g) j := by
  unfold sameVersionedRef at h
  split at h
  · next hij =>
    have heq : i = j := eq_of_beq hij
    subst heq
    rfl
  · cases hi : prior g i with
    | snapshot a₁ b₁ t₁ k₁ =>
      cases hj : prior g j with
      | snapshot a₂ b₂ t₂ k₂ =>
        simp only [hi, hj, Bool.and_eq_true, beq_iff_eq] at h
        rcases h with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
        rw [← prior_exec db g i, ← prior_exec db g j, hi, hj]
      | _ => simp [hi, hj] at h
    | _ => simp [hi] at h

theorem sameVersionedRef_schema (src : Schemas) (g : Graph) (i j : Nat)
    (hi : i < g.length) (hj : j < g.length)
    (h : sameVersionedRef g i j = true) :
    DAG.read (tabulate (Node.schema src) g) i = DAG.read (tabulate (Node.schema src) g) j := by
  unfold sameVersionedRef at h
  split at h
  · next hij =>
    have heq : i = j := eq_of_beq hij
    subst heq
    rfl
  · cases hpi : prior g i with
    | snapshot a₁ b₁ t₁ k₁ =>
      cases hpj : prior g j with
      | snapshot a₂ b₂ t₂ k₂ =>
        simp only [hpi, hpj, Bool.and_eq_true, beq_iff_eq] at h
        rcases h with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
        rw [← prior_schema_lt src g i hi, ← prior_schema_lt src g j hj, hpi, hpj]
      | _ => simp [hpi, hpj] at h
    | _ => simp [hpi] at h

/-- Check whether two nodes compute the exact same expression at the exact same version.
Matches exact node equality as well as `filter`, `project`, `calc`, and `snapshot` nodes
whose inputs are version-equivalent via `sameVersionedRef`. -/
def versionEquivNode (g : Graph) (n₁ n₂ : Node) : Bool :=
  if n₁ == n₂ then true
  else
    match n₁, n₂ with
    | .filter p₁ i₁, .filter p₂ i₂ =>
      p₁ == p₂ && sameVersionedRef g i₁ i₂
    | .project es₁ i₁, .project es₂ i₂ =>
      es₁ == es₂ && sameVersionedRef g i₁ i₂
    | .calc p₁ es₁ i₁, .calc p₂ es₂ i₂ =>
      p₁ == p₂ && es₁ == es₂ && sameVersionedRef g i₁ i₂
    | .snapshot a₁ b₁ t₁ i₁, .snapshot a₂ b₂ t₂ i₂ =>
      a₁ == a₂ && b₁ == b₂ && t₁ == t₂ && sameVersionedRef g i₁ i₂
    | _, _ => false

theorem versionEquivNode_sound (db : DB) (g : Graph) (n₁ n₂ : Node)
    (h : versionEquivNode g n₁ n₂ = true) :
    n₁.exec db (DAG.read (tables db g)) = n₂.exec db (DAG.read (tables db g)) := by
  unfold versionEquivNode at h
  split at h
  · next heq =>
    have hEq : n₁ = n₂ := eq_of_beq heq
    subst hEq
    rfl
  · cases n₁ with
    | filter p₁ i₁ =>
      cases n₂ with
      | filter p₂ i₂ =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        rcases h with ⟨rfl, href⟩
        simp [Node.exec, sameVersionedRef_sound db g _ _ href]
      | _ => simp at h
    | project es₁ i₁ =>
      cases n₂ with
      | project es₂ i₂ =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        rcases h with ⟨rfl, href⟩
        simp [Node.exec, sameVersionedRef_sound db g _ _ href]
      | _ => simp at h
    | «calc» p₁ es₁ i₁ =>
      cases n₂ with
      | «calc» p₂ es₂ i₂ =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        rcases h with ⟨⟨rfl, rfl⟩, href⟩
        simp [Node.exec, sameVersionedRef_sound db g _ _ href]
      | _ => simp at h
    | snapshot a₁ b₁ t₁ i₁ =>
      cases n₂ with
      | snapshot a₂ b₂ t₂ i₂ =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        rcases h with ⟨⟨⟨rfl, rfl⟩, rfl⟩, href⟩
        simp [Node.exec, sameVersionedRef_sound db g _ _ href]
      | _ => simp at h
    | _ => simp at h

theorem versionEquivNode_schema (src : Schemas) (g : Graph) (n₁ n₂ : Node)
    (h1 : n₁.refs.all (· < g.length) = true)
    (h2 : n₂.refs.all (· < g.length) = true)
    (h : versionEquivNode g n₁ n₂ = true) :
    n₁.schema src (DAG.read (tabulate (Node.schema src) g)) =
      n₂.schema src (DAG.read (tabulate (Node.schema src) g)) := by
  unfold versionEquivNode at h
  split at h
  · next heq =>
    have hEq : n₁ = n₂ := eq_of_beq heq
    subst hEq
    rfl
  · cases n₁ with
    | filter p₁ i₁ =>
      cases n₂ with
      | filter p₂ i₂ =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        rcases h with ⟨rfl, href⟩
        simp only [Node.refs, List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq] at h1 h2
        simp [Node.schema, sameVersionedRef_schema src g _ _ h1 h2 href]
      | _ => simp at h
    | project es₁ i₁ =>
      cases n₂ with
      | project es₂ i₂ =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        rcases h with ⟨rfl, href⟩
        simp only [Node.refs, List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq] at h1 h2
        simp [Node.schema, sameVersionedRef_schema src g _ _ h1 h2 href]
      | _ => simp at h
    | «calc» p₁ es₁ i₁ =>
      cases n₂ with
      | «calc» p₂ es₂ i₂ =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        rcases h with ⟨⟨rfl, rfl⟩, href⟩
        simp only [Node.refs, List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq] at h1 h2
        simp [Node.schema, sameVersionedRef_schema src g _ _ h1 h2 href]
      | _ => simp at h
    | snapshot a₁ b₁ t₁ i₁ =>
      cases n₂ with
      | snapshot a₂ b₂ t₂ i₂ =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        rcases h with ⟨⟨⟨rfl, rfl⟩, rfl⟩, href⟩
        simp only [Node.refs, List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq] at h1 h2
        simp [Node.schema, sameVersionedRef_schema src g _ _ h1 h2 href]
      | _ => simp at h
    | _ => simp at h

/-- **#37 Version-Aware Common Subexpression Elimination (`storage.version-aware-cse`)**:
Eliminates duplicate expressions at matching versions (including operators over duplicate
identical `Node.snapshot` references), while strictly preserving distinct `asOf` timestamps. -/
def versionAwareCSERule : Expansion where
  apply g n :=
    match (List.range g.length).find? (fun k => versionEquivNode g (prior g k) n) with
    | some k => .bypass k
    | none => .keep n
  sound := by
    intro db g n
    split
    · next k hk =>
      have hpred := List.find?_some hk
      change DAG.read (tables db g) k = n.exec db (DAG.read (tables db g))
      rw [← prior_exec db g k]
      exact versionEquivNode_sound db g (prior g k) n hpred
    · rfl

theorem versionAwareCSE_typed : versionAwareCSERule.Typed := by
  intro src g n hv hs
  have hv' := hv
  have hs' := hs
  simp only [valid, Bool.and_eq_true] at hv'
  rw [tabulate, List.all_cons, Bool.and_eq_true] at hs'
  simp only [versionAwareCSERule]
  split
  · next k hk =>
    have hmem := List.mem_range.mp (List.mem_of_find?_eq_some hk)
    have hpred := List.find?_some hk
    have hrefs := prior_valid_refs_lt g k hv'.2 hmem
    have hps := prior_schema_lt src g k hmem
    have hsch := versionEquivNode_schema src g (prior g k) n hrefs hv'.1 hpred
    refine ⟨hv'.2, hmem, hs'.2, ?_⟩
    exact hps.symm.trans hsch
  · exact Replacement.keep_typed _ _ _ hv hs

def versionAwareCSE : Pass := versionAwareCSERule.toPass "storage.version-aware-cse"

theorem versionAwareCSE_equivalent (g : Graph) : Equivalent (versionAwareCSE.apply g) g :=
  fun db => versionAwareCSE.sound db g

theorem versionAwareCSE_validate (sources : Schemas) (g : Graph) (s : Schema)
    (h : validate sources g = some s) : validate sources (versionAwareCSE.apply g) = some s :=
  versionAwareCSE_typed.validate_apply "storage.version-aware-cse" none sources g s h

/-- **Adversarial Counterexample (#37)**:
Two snapshots at distinct timestamps (`asOf = 3` vs `asOf = 7`) are NOT version-equivalent
and MUST NOT be merged by `versionAwareCSERule`. -/
theorem versionAwareCSE_distinct_versions_not_merged :
    let g : Graph := [.snapshot 0 1 3 0, .scan "t"]
    versionEquivNode g (prior g 0) (.snapshot 0 1 7 1) = false := by
  decide

/-! ## #38 Append-Only Specialization -/

/-- A delta is append-only when every entry has non-negative weight (no retractions). -/
def AppendOnly (d : Delta) : Prop :=
  ∀ c ∈ d, 0 ≤ c.weight

/-- Executable check for append-only deltas. -/
def appendOnlyBool (d : Delta) : Bool :=
  d.all fun c => decide (0 ≤ c.weight)

theorem appendOnlyBool_iff (d : Delta) :
    appendOnlyBool d = true ↔ AppendOnly d := by
  simp [appendOnlyBool, AppendOnly, List.all_eq_true]

/-- Workload-level append-only check on `SummonDB.Statistics.Changes`:
no deletes, no updates, and no negative retractions emitted. -/
def isAppendOnlyWorkload (c : Changes) : Bool :=
  (c.deletes == 0) && (c.updates == 0) && (c.negative == 0)

/-- Materialize an append-only delta directly into inserted rows without compaction. -/
def appendRows (d : Delta) : Table :=
  d.flatMap Change.replicateRow

/-- Every row weight in an append-only delta is non-negative. -/
theorem appendOnly_weight_nonneg {d : Delta} (h : AppendOnly d) (r : Row) :
    0 ≤ Delta.weight d r := by
  induction d with
  | nil => simp
  | cons c cs ih =>
    have hc : 0 ≤ c.weight := h c (List.mem_cons_self ..)
    have hcs : AppendOnly cs := fun e he => h e (List.mem_cons_of_mem c he)
    have hrest := ih hcs
    simp only [Delta.weight_cons]
    split <;> omega

/-- **Soundness of #38 (Unconditional Applicability)**:
Any append-only delta is applicable to every valid snapshot without underflow checks. -/
theorem appendOnly_applicable {s : Snapshot} {d : Delta}
    (hs : s.Valid) (hd : AppendOnly d) : d.Applicable s := by
  intro r
  have h1 := hs.2 r
  have h2 := appendOnly_weight_nonneg hd r
  omega

/-- Row count in `appendRows d` equals `Delta.weight d r` for any append-only delta. -/
theorem count_appendRows {d : Delta} (hd : AppendOnly d) (r : Row) :
    ((appendRows d).count r : Int) = Delta.weight d r := by
  induction d with
  | nil => rfl
  | cons c cs ih =>
    have hc : 0 ≤ c.weight := hd c (List.mem_cons_self ..)
    have hcs : AppendOnly cs := fun e he => hd e (List.mem_cons_of_mem c he)
    simp only [appendRows, List.flatMap_cons, List.count_append, Int.natCast_add, Delta.weight_cons]
    have ih' : ((cs.flatMap Change.replicateRow).count r : Int) = Delta.weight cs r := ih hcs
    rw [ih']
    congr 1
    simp only [Change.replicateRow, List.count_replicate]
    by_cases hcr : c.row = r
    · subst hcr
      simp only [beq_self_eq_true, ↓reduceIte]
      exact Int.toNat_of_nonneg hc
    · have hbeq : (c.row == r) = false := beq_false_of_ne hcr
      simp [hcr, hbeq]

/-- **Soundness of #38 (Direct Append Specialization)**:
For a valid snapshot `s` and append-only delta `d`, applying `d` and materializing
is bag-equivalent to directly appending `appendRows d` to `s.toTable` (no retraction
processing or compaction required). -/
theorem appendOnly_toTable_perm {s : Snapshot} {d : Delta}
    (hs : s.Valid) (hd : AppendOnly d) :
    (s.apply d).toTable.Perm (s.toTable ++ appendRows d) := by
  have happ := appendOnly_applicable hs hd
  rw [Snapshot.perm_iff_count_row]
  intro r
  have h1 := Snapshot.count_toTable (Snapshot.apply_valid happ) r
  rw [Snapshot.weight_apply, ← Snapshot.count_toTable hs r, ← count_appendRows hd r] at h1
  rw [← Int.natCast_add, ← List.count_append] at h1
  exact Int.ofNat_inj.mp h1

/-- **Soundness of #38 (Append-Only Filter Specialization)**:
For a stale filtered view `mv ≡ s.filter p` and an append-only delta `d`,
the updated filtered table is bag-equivalent to directly appending
`(appendRows d).filter (test p)` onto `mv.toTable`. -/
theorem appendOnly_filter_perm {s mv : Snapshot} {p : Pred} {d : Delta}
    (hs : s.Valid) (hmvVal : mv.Valid) (hmv : mv.Equiv (s.filter p))
    (hd : AppendOnly d) :
    ((s.apply d).toTable.filter (test p)).Perm (mv.toTable ++ (appendRows d).filter (test p)) := by
  have h1 : ((s.apply d).toTable.filter (test p)).Perm
      ((s.toTable ++ appendRows d).filter (test p)) :=
    (appendOnly_toTable_perm hs hd).filter (test p)
  rw [List.filter_append] at h1
  have hmvPerm : mv.toTable.Perm (s.toTable.filter (test p)) :=
    ((Snapshot.toTable_perm_iff_equiv hmvVal (Snapshot.valid_filter p hs)).mpr hmv).trans
      (Snapshot.toTable_filter_perm p hs)
  exact h1.trans (hmvPerm.symm.append_right _)

/-- Append-only deltas are closed under bilinear join `Delta.join`. -/
theorem appendOnly_join_nonneg (p : Pred) {dL dR : Delta}
    (hL : AppendOnly dL) (hR : AppendOnly dR) :
    AppendOnly (Delta.join p dL dR) := by
  intro c hc
  unfold Delta.join at hc
  rw [List.mem_flatMap] at hc
  rcases hc with ⟨cL, hcL, hcR⟩
  rw [List.mem_filterMap] at hcR
  rcases hcR with ⟨cR, hcRmem, hsome⟩
  dsimp only at hsome
  split at hsome
  · injection hsome with heq
    rw [← heq]
    exact Int.mul_nonneg (hL cL hcL) (hR cR hcRmem)
  · cases hsome

/-- **Soundness of #38 (Append-Only Join Delta Specialization)**:
When both inputs are valid snapshots and both deltas are append-only, the full bilinear
join delta `Delta.joinDelta p sL sR dL dR` is append-only (retraction-free), so the
join output can be maintained by direct table append without retractions. -/
theorem appendOnly_joinDelta_nonneg (p : Pred) {sL sR : Snapshot} {dL dR : Delta}
    (hsL : sL.Valid) (hsR : sR.Valid)
    (hL : AppendOnly dL) (hR : AppendOnly dR) :
    AppendOnly (Delta.joinDelta p sL sR dL dR) := by
  have hsL_nn : AppendOnly sL.entries := by
    intro c hc
    have hpos := ((Snapshot.valid_iff_all_pos sL).mp hsL).2 c hc
    omega
  have hsR_nn : AppendOnly sR.entries := by
    intro c hc
    have hpos := ((Snapshot.valid_iff_all_pos sR).mp hsR).2 c hc
    omega
  intro c hc
  unfold Delta.joinDelta at hc
  simp only [List.mem_append] at hc
  rcases hc with (h1 | h2) | h3
  · exact appendOnly_join_nonneg p hL hsR_nn c h1
  · exact appendOnly_join_nonneg p hsL_nn hR c h2
  · exact appendOnly_join_nonneg p hL hR c h3

theorem appendOnly_join_toTable_perm (p : Pred) {sL sR : Snapshot} {dL dR : Delta}
    (hsL : sL.Valid) (hsR : sR.Valid)
    (hL : AppendOnly dL) (hR : AppendOnly dR) :
    (joinRows .inner p (sL.apply dL).toTable (sR.apply dR).toTable).Perm
      ((Snapshot.join p sL sR).toTable ++ appendRows (Delta.joinDelta p sL sR dL dR)) := by
  have happL := appendOnly_applicable hsL hL
  have happR := appendOnly_applicable hsR hR
  have hinc := Snapshot.join_incremental_perm p happL happR
  have happ := appendOnly_toTable_perm (Snapshot.valid_join p hsL hsR)
    (appendOnly_joinDelta_nonneg p hsL hsR hL hR)
  exact hinc.symm.trans happ

/-- **Adversarial Counterexample (#38)**:
When a delta contains a retraction (`Delta.delete`), direct table append `s.toTable ++ appendRows d`
is UNSOUND because `appendRows (Delta.delete r) = []` leaves the deleted row behind. -/
theorem non_appendOnly_direct_append_unsound :
    let r : Row := [1]
    let s := Snapshot.ofTable [r]
    let d := Delta.delete r
    ¬ (s.apply d).toTable.Perm (s.toTable ++ appendRows d) := by
  intro r s d hperm
  have hlen := List.Perm.length_eq hperm
  dsimp only [r, s, d] at hlen
  have h1 : ((Snapshot.ofTable [[1]]).apply (Delta.delete [1])).toTable.length = 0 := by decide
  have h2 : ((Snapshot.ofTable [[1]]).toTable ++ appendRows (Delta.delete [1])).length = 1 := by
    decide
  omega

/-! ## #39 Visibility-Aware Predicate Pushdown -/

/-- Row-level visibility predicate matching `Node.exec` for `Node.snapshot a b t`. -/
def visPred (a b : Nat) (t : Cell) (r : Row) : Bool :=
  (Row.atCol r a |>.compare? t).any (· != .gt) &&
  ((Row.atCol r b == .null) || (Row.atCol r b |>.compare? t) == some .gt)

/-- Conservatively detect predicates `p` that provably contradict the snapshot
visibility window `[col a ≤ t ∧ (col b IS NULL ∨ col b > t)]`. -/
def visContradicts (a b : Nat) (t : Cell) : Pred → Bool
  | .const false => true
  | .isNull (.col a') => a == a'
  | .gt (.col a') (.lit t') => a == a' && t == t'
  | .gt (.lit t') (.col b') => b == b' && t == t'
  | .eq (.col b') (.lit t') => b == b' && t == t'
  | .eq (.lit t') (.col b') => b == b' && t == t'
  | .and p₁ p₂ => visContradicts a b t p₁ || visContradicts a b t p₂
  | _ => a == b

/-- Whenever `visContradicts a b t p = true`, no row can satisfy both `test p` and
`visPred a b t`. -/
theorem visContradicts_sound (a b : Nat) (t : Cell) (p : Pred)
    (h : visContradicts a b t p = true) (r : Row) :
    (visPred a b t r && test p r) = false := by
  have hSameCol : a = b → visPred a b t r = false := by
    intro hab
    subst hab
    unfold visPred
    cases hc : (Row.atCol r a).compare? t with
    | none => simp
    | some ord =>
      cases hnull : (Row.atCol r a == .null) with
      | true =>
        have heq : Row.atCol r a = .null := eq_of_beq hnull
        rw [heq] at hc
        cases t with
        | scalar x => cases x <;> simp [Cell.compare?, Cell.null] at hc
        | array _ | record _ | map _ => simp [Cell.compare?, Cell.null] at hc
      | false =>
        cases ord <;> simp
  induction p with
  | const v =>
    cases v
    · simp [test, Pred.eval, Truth.accept]
    · simp only [visContradicts, beq_iff_eq] at h
      simp [hSameCol h]
  | isNull e =>
    cases e with
    | col a' =>
      simp only [visContradicts, beq_iff_eq] at h
      subst h
      cases htest : test (.isNull (.col a)) r with
      | false => simp
      | true =>
        have hnull : Row.atCol r a = .null := by
          simpa [test, Pred.eval, Expr.eval, Truth.accept] using htest
        have hcmp : Cell.compare? .null t = none := by
          cases t with
          | scalar x => cases x <;> rfl
          | array _ | record _ | map _ => rfl
        simp [visPred, hnull, hcmp]
    | _ =>
      simp only [visContradicts, beq_iff_eq] at h
      simp [hSameCol h]
  | gt e₁ e₂ =>
    cases e₁ with
    | col a' =>
      cases e₂ with
      | lit t' =>
        simp only [visContradicts, Bool.and_eq_true, beq_iff_eq] at h
        rcases h with ⟨rfl, rfl⟩
        cases htest : test (.gt (.col a) (.lit t)) r with
        | false => simp
        | true =>
          have hev : (Pred.gt (.col a) (.lit t)).eval r = some true := by
            simp only [test, Truth.accept] at htest
            cases he : (Pred.gt (.col a) (.lit t)).eval r with
            | none => simp [he] at htest
            | some v => cases v <;> simp [he] at htest ⊢
          have hgt : (Row.atCol r a).compare? t = some .gt :=
            (Pred.gt_spec r (.col a) (.lit t)).mp hev
          simp [visPred, hgt]
      | _ =>
        simp only [visContradicts, beq_iff_eq] at h
        simp [hSameCol h]
    | lit t' =>
      cases e₂ with
      | col b' =>
        simp only [visContradicts, Bool.and_eq_true, beq_iff_eq] at h
        rcases h with ⟨rfl, rfl⟩
        cases htest : test (.gt (.lit t) (.col b)) r with
        | false => simp
        | true =>
          have hev : (Pred.gt (.lit t) (.col b)).eval r = some true := by
            simp only [test, Truth.accept] at htest
            cases he : (Pred.gt (.lit t) (.col b)).eval r with
            | none => simp [he] at htest
            | some v => cases v <;> simp [he] at htest ⊢
          have hgt : t.compare? (Row.atCol r b) = some .gt :=
            (Pred.gt_spec r (.lit t) (.col b)).mp hev
          have hnn : Row.atCol r b ≠ .null := by
            intro hn
            rw [hn] at hgt
            cases t with
            | scalar x => cases x <;> simp [Cell.compare?, Cell.null] at hgt
            | array _ | record _ | map _ => simp [Cell.compare?, Cell.null] at hgt
          have hnotgt : (Row.atCol r b).compare? t ≠ some .gt :=
            Cell.compare?_asymm_gt hgt
          have hbeqNull : (Row.atCol r b == .null) = false := beq_false_of_ne hnn
          have hbeqGt : ((Row.atCol r b).compare? t == some .gt) = false :=
            beq_false_of_ne hnotgt
          simp [visPred, hbeqNull, hbeqGt]
      | _ =>
        simp only [visContradicts, beq_iff_eq] at h
        simp [hSameCol h]
    | _ =>
      simp only [visContradicts, beq_iff_eq] at h
      simp [hSameCol h]
  | eq e₁ e₂ =>
    cases e₁ with
    | col b' =>
      cases e₂ with
      | lit t' =>
        simp only [visContradicts, Bool.and_eq_true, beq_iff_eq] at h
        rcases h with ⟨rfl, rfl⟩
        cases htest : test (.eq (.col b) (.lit t)) r with
        | false => simp
        | true =>
          have hev : (Pred.eq (.col b) (.lit t)).eval r = some true := by
            simp only [test, Truth.accept] at htest
            cases he : (Pred.eq (.col b) (.lit t)).eval r with
            | none => simp [he] at htest
            | some v => cases v <;> simp [he] at htest ⊢
          have ⟨hnn, heq⟩ := (Pred.eq_spec r (.col b) (.lit t)).mp hev
          have heq' : Row.atCol r b = t := heq
          have hbeqNull : (Row.atCol r b == .null) = false := beq_false_of_ne hnn
          have hbeqGt : ((Row.atCol r b).compare? t == some .gt) = false := by
            rw [heq']
            exact beq_false_of_ne (Cell.compare?_self_ne_gt t)
          simp [visPred, hbeqNull, hbeqGt]
      | _ =>
        simp only [visContradicts, beq_iff_eq] at h
        simp [hSameCol h]
    | lit t' =>
      cases e₂ with
      | col b' =>
        simp only [visContradicts, Bool.and_eq_true, beq_iff_eq] at h
        rcases h with ⟨rfl, rfl⟩
        cases htest : test (.eq (.lit t) (.col b)) r with
        | false => simp
        | true =>
          have hev : (Pred.eq (.lit t) (.col b)).eval r = some true := by
            simp only [test, Truth.accept] at htest
            cases he : (Pred.eq (.lit t) (.col b)).eval r with
            | none => simp [he] at htest
            | some v => cases v <;> simp [he] at htest ⊢
          have ⟨hnnT, heq⟩ := (Pred.eq_spec r (.lit t) (.col b)).mp hev
          have heq' : Row.atCol r b = t := heq.symm
          have hnn : Row.atCol r b ≠ .null := heq' ▸ hnnT
          have hbeqNull : (Row.atCol r b == .null) = false := beq_false_of_ne hnn
          have hbeqGt : ((Row.atCol r b).compare? t == some .gt) = false := by
            rw [heq']
            exact beq_false_of_ne (Cell.compare?_self_ne_gt t)
          simp [visPred, hbeqNull, hbeqGt]
      | _ =>
        simp only [visContradicts, beq_iff_eq] at h
        simp [hSameCol h]
    | _ =>
      simp only [visContradicts, beq_iff_eq] at h
      simp [hSameCol h]
  | and p₁ p₂ ih₁ ih₂ =>
    simp only [visContradicts, Bool.or_eq_true] at h
    rw [test_and]
    rcases h with h₁ | h₂
    · have h1 := ih₁ h₁
      cases hv : visPred a b t r <;> cases hp1 : test p₁ r <;> cases hp2 : test p₂ r <;>
        simp_all
    · have h2 := ih₂ h₂
      cases hv : visPred a b t r <;> cases hp1 : test p₁ r <;> cases hp2 : test p₂ r <;>
        simp_all
  | _ =>
    simp only [visContradicts, beq_iff_eq] at h
    simp [hSameCol h]

/-- **#39 Visibility-Aware Predicate Pushdown (`storage.visibility-pushdown`)**:
For `filter p (snapshot a b t inner)`:
1. If `visContradicts a b t p` is true, eliminates the snapshot scan completely and
   rewrites to `.filter (.const false) inner`.
2. Otherwise pushes `filter p` below `snapshot a b t`, producing
   `snapshot a b t (filter p inner)` with exact row order, multiplicities, and schema. -/
def visibilityPushdownRule : Expansion where
  apply g n := match n with
    | .filter p k =>
      match prior g k with
      | .snapshot a b t inner =>
        if visContradicts a b t p then
          .keep (.filter (.const false) inner)
        else
          { nodes := [.snapshot a b t 0, .filter p inner], output := 0 }
      | _ => .keep n
    | _ => .keep n
  sound := by
    intro db g n
    cases n with
    | filter p k =>
      cases hpk : prior g k with
      | snapshot a b t inner =>
        simp only [hpk]
        have hsnap : DAG.read (tables db g) k =
            (DAG.read (tables db g) inner).filter (visPred a b t) := by
          rw [← prior_exec db g k, hpk]
          rfl
        split
        · next hcontra =>
          change (DAG.read (tables db g) inner).filter (test (.const false)) =
            (DAG.read (tables db g) k).filter (test p)
          rw [hsnap, List.filter_filter]
          have h1 : (DAG.read (tables db g) inner).filter (test (.const false)) = [] := by
            simp [test, Pred.eval, Truth.accept]
          have h2 : (DAG.read (tables db g) inner).filter
              (fun r => visPred a b t r && test p r) = [] := by
            apply List.filter_eq_nil_iff.mpr
            intro r _
            simp [visContradicts_sound a b t p hcontra r]
          rw [h1]
          symm
          simpa [Bool.and_comm] using h2
        · change ((DAG.read (tables db g) inner).filter (test p)).filter (visPred a b t) =
            (DAG.read (tables db g) k).filter (test p)
          rw [hsnap, List.filter_filter, List.filter_filter]
          apply List.filter_congr
          intro r _
          exact Bool.and_comm _ _
      | _ => simp only [hpk]; rfl
    | _ => rfl

theorem visibilityPushdown_typed : visibilityPushdownRule.Typed := by
  intro src g n hv hs
  cases n with
  | filter p k =>
    have hv' := hv
    have hs' := hs
    simp only [valid, Bool.and_eq_true, Node.refs, List.all_cons, List.all_nil,
      Bool.and_true, decide_eq_true_eq] at hv'
    rw [tabulate, List.all_cons, Bool.and_eq_true] at hs'
    cases hpk : prior g k with
    | snapshot a b t inner =>
      simp only [visibilityPushdownRule, hpk]
      have hrefs := prior_valid_refs_lt g k hv'.2 hv'.1
      rw [hpk] at hrefs
      simp only [Node.refs, List.all_cons, List.all_nil, Bool.and_true,
        decide_eq_true_eq] at hrefs
      have hps := prior_schema_lt src g k hv'.1
      rw [hpk] at hps
      have hfk := filter_schema_eq_input src _ p k hs'.1
      have hksome : (DAG.read (tabulate (Node.schema src) g) k).isSome = true := by
        rw [hfk]; exact hs'.1
      have hsnapsome : ((Node.snapshot a b t inner).schema src
          (DAG.read (tabulate (Node.schema src) g))).isSome = true := by
        rw [hps]; exact hksome
      have hinner_eq : DAG.read (tabulate (Node.schema src) g) inner =
          DAG.read (tabulate (Node.schema src) g) k := by
        rw [← hps]
        exact snapshot_schema_eq_input src _ a b t inner hsnapsome
      split
      · have hfilt : (Node.filter (.const false) inner).schema src
            (DAG.read (tabulate (Node.schema src) g)) =
            (Node.filter p k).schema src (DAG.read (tabulate (Node.schema src) g)) := by
          rw [← hfk, ← hinner_eq]
          cases h : DAG.read (tabulate (Node.schema src) g) inner with
          | none => simp [Node.schema, h]
          | some s => simp [Node.schema, Pred.validFor, guard, h]
        refine ⟨?_, Nat.zero_lt_succ _, ?_, hfilt⟩
        · simp [Replacement.keep, valid, Node.refs, hrefs, hv'.2]
        · simp only [Replacement.keep, List.cons_append, List.nil_append, tabulate,
            List.all_cons, Bool.and_eq_true, hfilt]
          exact hs'
      · have hfilt_inner : (Node.filter p inner).schema src
            (DAG.read (tabulate (Node.schema src) g)) =
            (Node.filter p k).schema src (DAG.read (tabulate (Node.schema src) g)) := by
          simp [Node.schema, hinner_eq]
        have houter : (Node.snapshot a b t 0).schema src
            (DAG.read (tabulate (Node.schema src) (.filter p inner :: g))) =
            (Node.filter p k).schema src (DAG.read (tabulate (Node.schema src) g)) := by
          have h0 : DAG.read (tabulate (Node.schema src) (.filter p inner :: g)) 0 =
              DAG.read (tabulate (Node.schema src) g) inner := by
            change (Node.filter p inner).schema src (DAG.read (tabulate (Node.schema src) g)) = _
            rw [hfilt_inner, ← hfk, hinner_eq]
          change (Node.snapshot a b t 0).schema src
              (DAG.read (tabulate (Node.schema src) (.filter p inner :: g))) = _
          simp only [Node.schema, h0]
          change (Node.snapshot a b t inner).schema src
              (DAG.read (tabulate (Node.schema src) g)) = _
          exact hps.trans hfk
        refine ⟨?_, Nat.zero_lt_succ _, ?_, houter⟩
        · simp [valid, Node.refs, hrefs, hv'.2]
        · simp only [List.cons_append, List.nil_append, tabulate, List.all_cons, Bool.and_eq_true]
          refine ⟨?_, ?_, hs'.2⟩
          · change ((Node.snapshot a b t 0).schema src
              (DAG.read (tabulate (Node.schema src) (.filter p inner :: g)))).isSome = true
            rw [houter]; exact hs'.1
          · rw [hfilt_inner]; exact hs'.1
    | _ =>
      simp only [visibilityPushdownRule, hpk]
      exact Replacement.keep_typed _ _ _ hv hs
  | _ => exact Replacement.keep_typed _ _ _ hv hs

def visibilityPushdown : Pass := visibilityPushdownRule.toPass "storage.visibility-pushdown"

theorem visibilityPushdown_equivalent (g : Graph) : Equivalent (visibilityPushdown.apply g) g :=
  fun db => visibilityPushdown.sound db g

theorem visibilityPushdown_validate (sources : Schemas) (g : Graph) (s : Schema)
    (h : validate sources g = some s) : validate sources (visibilityPushdown.apply g) = some s :=
  visibilityPushdown_typed.validate_apply "storage.visibility-pushdown" none sources g s h

end SummonDB.Rules.Storage.VersionedIncremental
