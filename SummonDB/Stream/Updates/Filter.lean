import SummonDB.Stream.Updates.Snapshot

namespace SummonDB.Stream

/-! ## Incremental Filter Correctness -/

namespace Delta

/-- Applicability is preserved by filtering both the snapshot and the delta. -/
theorem applicable_filterPred (p : Pred) {s : Snapshot} {d : Delta}
    (h : d.Applicable s) : (filterPred p d).Applicable (s.filter p) := by
  intro r
  simp only [Snapshot.weight_filter, weight_filterPred]
  cases test p r
  · simp
  · simpa using h r

end Delta

namespace Snapshot

private theorem count_filter_eq (p : Row → Bool) (t : Table) (r : Row) :
    ((t.filter p).count r : Int) = if p r then (t.count r : Int) else 0 := by
  induction t with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons, List.count_cons]
    cases hpx : p x
    · simp only [Bool.false_eq_true, ↓reduceIte, ih]
      by_cases hxr : x = r
      · subst hxr; simp [hpx]
      · have hbeq : (x == r) = false := beq_false_of_ne hxr
        simp [hbeq]
    · simp only [↓reduceIte, List.count_cons, Int.natCast_add, ih]
      by_cases hxr : x = r
      · subst hxr; simp [hpx]
      · have hbeq : (x == r) = false := beq_false_of_ne hxr
        simp [hbeq]

/-- Batch table equivalence for `Snapshot.filter`: filtering a valid snapshot matches
filtering its materialized table with SummonDB's `test p`. -/
theorem toTable_filter_perm (p : Pred) {s : Snapshot} (hs : s.Valid) :
    (s.filter p).toTable.Perm (s.toTable.filter (test p)) := by
  rw [perm_iff_count_row]
  intro r
  have h1 := count_toTable (valid_filter p hs) r
  have h2 := count_filter_eq (test p) s.toTable r
  have h3 := count_toTable hs r
  rw [weight_filter] at h1
  rw [h3] at h2
  exact Int.ofNat_inj.mp (h1.trans h2.symm)

/-- DBSP linearity for filter on snapshots:
`σ_p(s + Δ) ≡ σ_p(s) + σ_p(Δ)`. -/
theorem filter_apply_equiv (p : Pred) (s : Snapshot) (d : Delta) :
    ((s.apply d).filter p).Equiv ((s.filter p).apply (Delta.filterPred p d)) := by
  intro r
  simp only [weight_filter, weight_apply, Delta.weight_filterPred]
  cases test p r <;> simp

/-- **Incremental Filter Soundness (Bag Equivalence)**:
Applying the filtered delta to the filtered snapshot and materializing the result
matches batch `Table.filter (test p)` on the updated snapshot's table. -/
theorem filter_incremental_perm (p : Pred) {s : Snapshot} {d : Delta}
    (hd : d.Applicable s) :
    ((s.filter p).apply (Delta.filterPred p d)).toTable.Perm
      ((s.apply d).toTable.filter (test p)) := by
  have hv1 : ((s.filter p).apply (Delta.filterPred p d)).Valid :=
    apply_valid (Delta.applicable_filterPred p hd)
  have hv2 : ((s.apply d).filter p).Valid :=
    valid_filter p (apply_valid hd)
  have hperm1 : ((s.filter p).apply (Delta.filterPred p d)).toTable.Perm
      ((s.apply d).filter p).toTable :=
    (toTable_perm_iff_equiv hv1 hv2).mpr (fun r => ((filter_apply_equiv p s d) r).symm)
  exact hperm1.trans (toTable_filter_perm p (apply_valid hd))

end Snapshot

/-! ### Stateful Incremental Filter View -/

/-- Executable incremental filter operator maintaining a committed filtered snapshot. -/
structure FilterView where
  pred : Pred
  output : Snapshot
  deriving Repr, DecidableEq, Hashable

namespace FilterView

/-- Initialize an incremental filter view from a committed input snapshot. -/
def init (p : Pred) (s : Snapshot) : FilterView :=
  ⟨p, s.filter p⟩

/-- Process one signed delta, returning the updated view and the emitted output delta. -/
def step (v : FilterView) (d : Delta) : FilterView × Delta :=
  let outDelta := Delta.filterPred v.pred d
  (⟨v.pred, v.output.apply outDelta⟩, outDelta)

/-- Process a sequence of signed deltas, accumulating the net emitted output delta. -/
def stepList (v : FilterView) : List Delta → FilterView × Delta
  | [] => (v, [])
  | d :: ds =>
    let (v₁, out₁) := v.step d
    let (v₂, out₂) := v₁.stepList ds
    (v₂, out₁ ++ out₂)

/-- Committed-boundary invariant relating the view's stored snapshot to the source snapshot. -/
def Invariant (s : Snapshot) (v : FilterView) : Prop :=
  v.output.Valid ∧ v.output.Equiv (s.filter v.pred)

theorem init_invariant (p : Pred) {s : Snapshot} (hs : s.Valid) :
    (init p s).Invariant s :=
  ⟨Snapshot.valid_filter p hs, fun _ => rfl⟩

theorem step_invariant {s : Snapshot} {v : FilterView} {d : Delta}
    (hd : d.Applicable s) (hinv : v.Invariant s) :
    (v.step d).1.Invariant (s.apply d) := by
  have happOut : (Delta.filterPred v.pred d).Applicable v.output := by
    intro r
    rw [hinv.2 r]
    exact Delta.applicable_filterPred v.pred hd r
  refine ⟨Snapshot.apply_valid happOut, ?_⟩
  intro r
  have hEq := ((Snapshot.filter_apply_equiv v.pred s d) r).symm
  rw [Snapshot.weight_apply] at hEq
  simpa [step, Snapshot.weight_apply, hinv.2 r] using hEq

/-- Applying a delta through `FilterView.step` and reading the updated view matches
batch filtering on the updated snapshot table. -/
theorem step_sound {s : Snapshot} {v : FilterView} {d : Delta}
    (hd : d.Applicable s) (hinv : v.Invariant s) :
    (v.step d).1.output.toTable.Perm ((s.apply d).toTable.filter (test v.pred)) := by
  have hnext := step_invariant hd hinv
  have hval := Snapshot.apply_valid hd
  have hperm := (Snapshot.toTable_perm_iff_equiv hnext.1 (Snapshot.valid_filter v.pred hval)).mpr hnext.2
  exact hperm.trans (Snapshot.toTable_filter_perm v.pred hval)

/-- The emitted output delta equals the pointwise weight difference between the new
and old filtered snapshots. -/
theorem step_delta_exact {s : Snapshot} {v : FilterView} (d : Delta)
    (hinv : v.Invariant s) (r : Row) :
    Delta.weight (v.step d).2 r =
      ((s.apply d).filter v.pred).weight r - v.output.weight r := by
  rw [hinv.2 r]
  simp only [step, Snapshot.weight_filter, Snapshot.weight_apply, Delta.weight_filterPred]
  cases test v.pred r <;> simp

/-- An empty input delta emits no changes and preserves the view weights. -/
theorem step_zero (v : FilterView) :
    (v.step []).2 = [] ∧ (v.step []).1.output.Equiv v.output := by
  refine ⟨rfl, ?_⟩
  intro r
  simp [step, Delta.filterPred]

/-- Stepping through two consecutive deltas agrees with a single combined delta on both
the final view snapshot and the net emitted output delta. -/
theorem step_combine_equiv (v : FilterView) (d₁ d₂ : Delta) :
    let (v₁, out₁) := v.step d₁
    let (v₂, out₂) := v₁.step d₂
    let (vc, outc) := v.step (d₁ ++ d₂)
    v₂.output.Equiv vc.output ∧ Delta.Equiv (out₁ ++ out₂) outc := by
  constructor
  · intro r
    simp only [step, Snapshot.weight_apply, Delta.weight_filterPred, Delta.weight_append]
    cases test v.pred r
    · simp
    · simp; omega
  · intro r
    simp only [step, Delta.weight_append, Delta.weight_filterPred]
    cases test v.pred r <;> simp

/-- Applying a delta followed by its retraction restores the view snapshot weights
and produces a zero net output delta. -/
theorem step_retract_equiv (v : FilterView) (d : Delta) :
    let (v₁, out₁) := v.step d
    let (v₂, out₂) := v₁.step (Delta.neg d)
    v₂.output.Equiv v.output ∧ Delta.Equiv (out₁ ++ out₂) [] := by
  constructor
  · intro r
    simp only [step, Snapshot.weight_apply, Delta.weight_filterPred, Delta.weight_neg]
    cases test v.pred r <;> simp
  · intro r
    simp only [step, Delta.weight_append, Delta.weight_filterPred, Delta.weight_neg,
      Delta.weight_nil]
    cases test v.pred r <;> simp

/-- Processing a list of batches agrees at the final boundary with applying their
flattened delta in one step. -/
theorem stepList_equiv (v : FilterView) (ds : List Delta) :
    let (vf, outf) := v.stepList ds
    let (vc, outc) := v.step ds.flatten
    vf.output.Equiv vc.output ∧ Delta.Equiv outf outc := by
  induction ds generalizing v with
  | nil =>
    refine ⟨?_, ?_⟩
    · intro r; simp [stepList, step, Delta.filterPred]
    · intro r; simp [stepList, step, Delta.filterPred]
  | cons d rest ih =>
    simp only [stepList, List.flatten_cons]
    have hrest := ih (v.step d).1
    have hcomb := step_combine_equiv v d rest.flatten
    refine ⟨?_, ?_⟩
    · intro r
      exact (hrest.1 r).trans (hcomb.1 r)
    · intro r
      simp only [Delta.weight_append]
      rw [hrest.2 r]
      have hc := hcomb.2 r
      simpa [step, Delta.weight_append] using hc

end FilterView

end SummonDB.Stream
