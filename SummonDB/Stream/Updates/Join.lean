import Mathlib.Algebra.BigOperators.Group.List.Basic
import SummonDB.Stream.Updates.Snapshot
import SummonDB.Semantics.Joins

namespace SummonDB.Stream

/-! ## Bilinear Signed Join Delta Laws (DBSP)

For inner joins `L ⋈_p R` on signed Z-sets (deltas/snapshots), the exact incremental
update law for simultaneous changes `ΔL` and `ΔR` is bilinear:

  `Δ(L ⋈_p R) = (ΔL ⋈_p R) + (L ⋈_p ΔR) + (ΔL ⋈_p ΔR)`

Omitting the cross term `ΔL ⋈_p ΔR` is unsound when both inputs change in the same batch;
we prove both the exact bilinear law and an explicit counterexample to omitting the cross term.
-/

namespace Delta

/-- Bilinear product of two signed deltas under join predicate `p`:
each pair `(c₁, c₂)` produces `⟨c₁.row ++ c₂.row, c₁.weight * c₂.weight⟩` when `test p` accepts. -/
def join (p : Pred) (dL dR : Delta) : Delta :=
  dL.flatMap fun cL =>
    dR.filterMap fun cR =>
      let r := cL.row ++ cR.row
      if test p r then some ⟨r, cL.weight * cR.weight⟩ else none

/-- Exact incremental join delta for simultaneous updates `dL` and `dR` to committed snapshots
`sL` and `sR`, including the bilinear cross term `dL ⋈_p dR`. -/
def joinDelta (p : Pred) (sL sR : Snapshot) (dL dR : Delta) : Delta :=
  join p dL sR.entries ++ join p sL.entries dR ++ join p dL dR

/-- Helper: weight of joining a single change `cL` with a delta `dR`. -/
private def joinSingle (p : Pred) (cL : Change) (dR : Delta) : Delta :=
  dR.filterMap fun cR =>
    let r := cL.row ++ cR.row
    if test p r then some ⟨r, cL.weight * cR.weight⟩ else none

private theorem join_nil_left (p : Pred) (dR : Delta) : join p [] dR = [] := rfl

private theorem join_cons_left (p : Pred) (cL : Change) (csL dR : Delta) :
    join p (cL :: csL) dR = joinSingle p cL dR ++ join p csL dR := rfl

private theorem weight_joinSingle_nil (p : Pred) (cL : Change) (r : Row) :
    weight (joinSingle p cL []) r = 0 := rfl

private theorem weight_joinSingle_cons (p : Pred) (cL cR : Change) (csR : Delta) (r : Row) :
    weight (joinSingle p cL (cR :: csR)) r =
      (if test p (cL.row ++ cR.row) ∧ cL.row ++ cR.row = r then cL.weight * cR.weight else 0) +
      weight (joinSingle p cL csR) r := by
  unfold joinSingle
  simp only [List.filterMap_cons]
  cases hp : test p (cL.row ++ cR.row)
  · simp [joinSingle]
  · simp only [↓reduceIte, weight_cons, true_and]

private theorem weight_joinSingle_append (p : Pred) (cL : Change) (dR₁ dR₂ : Delta) (r : Row) :
    weight (joinSingle p cL (dR₁ ++ dR₂)) r =
      weight (joinSingle p cL dR₁) r + weight (joinSingle p cL dR₂) r := by
  induction dR₁ with
  | nil => simp [joinSingle]
  | cons cR csR ih =>
    simp only [List.cons_append, weight_joinSingle_cons, ih, Int.add_assoc]

private theorem weight_joinSingle_of_row_eq (p : Pred) (cL : Change) (dR : Delta) (r : Row) :
    weight (joinSingle p cL dR) r =
      cL.weight * (if test p r then
        (dR.map fun cR => if cL.row ++ cR.row = r then cR.weight else 0).sum
      else 0) := by
  induction dR with
  | nil => simp [joinSingle]
  | cons cR csR ih =>
    rw [weight_joinSingle_cons, ih]
    simp only [List.map_cons, List.sum_cons]
    by_cases hrow : cL.row ++ cR.row = r
    · rw [hrow]
      cases hp : test p r <;> simp [Int.mul_add]
    · simp [hrow]

/-- Pointwise sum formula for `weight (join p dL dR) r`:
sum over all pairs `(cL, cR)` whose concatenation is `r` and passes `test p`. -/
private theorem weight_join_append_left (p : Pred) (dL₁ dL₂ dR : Delta) (r : Row) :
    weight (join p (dL₁ ++ dL₂) dR) r = weight (join p dL₁ dR) r + weight (join p dL₂ dR) r := by
  induction dL₁ with
  | nil => simp [join]
  | cons cL csL ih =>
    simp only [List.cons_append, join_cons_left, weight_append, ih, Int.add_assoc]

private theorem weight_join_append_right (p : Pred) (dL dR₁ dR₂ : Delta) (r : Row) :
    weight (join p dL (dR₁ ++ dR₂)) r = weight (join p dL dR₁) r + weight (join p dL dR₂) r := by
  induction dL with
  | nil => simp [join]
  | cons cL csL ih =>
    simp only [join_cons_left, weight_append, weight_joinSingle_append, ih]
    omega

/-- Bilinearity on the left: `join p (dL₁ ++ dL₂) dR ≡ join p dL₁ dR ++ join p dL₂ dR`. -/
theorem join_add_left_equiv (p : Pred) (dL₁ dL₂ dR : Delta) :
    Equiv (join p (dL₁ ++ dL₂) dR) (join p dL₁ dR ++ join p dL₂ dR) := by
  intro r
  rw [weight_join_append_left, weight_append]

/-- Bilinearity on the right: `join p dL (dR₁ ++ dR₂) ≡ join p dL dR₁ ++ join p dL dR₂`. -/
theorem join_add_right_equiv (p : Pred) (dL dR₁ dR₂ : Delta) :
    Equiv (join p dL (dR₁ ++ dR₂)) (join p dL dR₁ ++ join p dL dR₂) := by
  intro r
  rw [weight_join_append_right, weight_append]

/-- Exact sum-over-splits formula for `weight (joinSingle p cL dR) r` in terms of `weight dR`. -/
private theorem sum_concat_eq_weight_of_prefix (a r : Row) (dR : Delta) :
    (dR.map fun cR => if a ++ cR.row = r then cR.weight else 0).sum =
      if a.isPrefixOf r then weight dR (r.drop a.length) else 0 := by
  induction dR with
  | nil => simp
  | cons cR csR ih =>
    simp only [List.map_cons, List.sum_cons, ih, weight_cons]
    by_cases hpref : a.isPrefixOf r = true
    · simp only [hpref, ↓reduceIte]
      have hdrop : a ++ r.drop a.length = r := by
        have h := List.isPrefixOf_iff_prefix.mp hpref
        rcases h with ⟨t, ht⟩
        rw [← ht, List.drop_left]
      have heq : (a ++ cR.row = r) ↔ (cR.row = r.drop a.length) := by
        constructor
        · intro h
          have : a ++ cR.row = a ++ r.drop a.length := h.trans hdrop.symm
          exact List.append_cancel_left this
        · intro h
          rw [h, hdrop]
      by_cases hc : cR.row = r.drop a.length
      · have hac : a ++ cR.row = r := heq.mpr hc
        simp only [hac, hc, hdrop, ↓reduceIte]
      · have hac : a ++ cR.row ≠ r := fun h => hc (heq.mp h)
        simp only [hac, hc, ↓reduceIte]
    · have hfalse : a.isPrefixOf r = false := Bool.eq_false_iff.mpr hpref
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
      have hne : a ++ cR.row ≠ r := by
        intro h
        have hp : a <+: r := ⟨cR.row, h⟩
        exact hpref (List.isPrefixOf_iff_prefix.mpr hp)
      simp [hne]

/-- `join p dL dR` depends on `dR` only through `weight dR`. -/
theorem weight_join_congr_right (p : Pred) (dL : Delta) {dR₁ dR₂ : Delta}
    (hR : Equiv dR₁ dR₂) (r : Row) :
    weight (join p dL dR₁) r = weight (join p dL dR₂) r := by
  induction dL with
  | nil => rfl
  | cons cL csL ih =>
    simp only [join_cons_left, weight_append, ih]
    congr 1
    rw [weight_joinSingle_of_row_eq, weight_joinSingle_of_row_eq,
      sum_concat_eq_weight_of_prefix, sum_concat_eq_weight_of_prefix,
      hR (r.drop cL.row.length)]

/-- Helper: express `weight (join p dL dR) r` in terms of `weight dL` summed over prefixes of `r`. -/
private theorem weight_join_eq_sum_splits (p : Pred) (dL dR : Delta) (r : Row) :
    weight (join p dL dR) r =
      if test p r then
        ((List.range (r.length + 1)).map fun k =>
          weight dL (r.take k) * weight dR (r.drop k)).sum
      else 0 := by
  induction dL with
  | nil =>
    simp only [join_nil_left, weight_nil]
    split
    · symm
      apply List.sum_eq_zero
      intro x hx
      rw [List.mem_map] at hx
      rcases hx with ⟨k, _, rfl⟩
      simp
    · rfl
  | cons cL csL ih =>
    simp only [join_cons_left, weight_append, ih, weight_joinSingle_of_row_eq,
      sum_concat_eq_weight_of_prefix]
    cases hp : test p r
    · simp
    · simp only [↓reduceIte]
      -- Split the RHS sum using `weight (cL :: csL) (r.take k)`
      have hsplit :
          ((List.range (r.length + 1)).map fun k =>
            weight (cL :: csL) (r.take k) * weight dR (r.drop k)).sum =
          ((List.range (r.length + 1)).map fun k =>
            (if cL.row = r.take k then cL.weight else 0) * weight dR (r.drop k)).sum +
          ((List.range (r.length + 1)).map fun k =>
            weight csL (r.take k) * weight dR (r.drop k)).sum := by
        have hsum_add : ∀ (xs : List Nat) (f g : Nat → Int),
            (xs.map fun k => f k + g k).sum = (xs.map f).sum + (xs.map g).sum := by
          intro xs f g
          induction xs with
          | nil => simp
          | cons y ys ihy =>
            simp only [List.map_cons, List.sum_cons, ihy]
            omega
        rw [← hsum_add]
        congr 1
        apply List.map_congr_left
        intro k _
        simp only [weight_cons, Int.add_mul]
      rw [hsplit]
      congr 1
      -- Show the single-entry term equals the sum over `k ∈ List.range (r.length + 1)`.
      by_cases hpref : cL.row.isPrefixOf r = true
      · simp only [hpref, ↓reduceIte]
        have hpr := List.isPrefixOf_iff_prefix.mp hpref
        rcases hpr with ⟨t, ht⟩
        have hlen : cL.row.length ≤ r.length := by
          rw [← ht, List.length_append]; omega
        have hmem : cL.row.length ∈ List.range (r.length + 1) :=
          List.mem_range.mpr (by omega)
        have htake_eq : ∀ k ∈ List.range (r.length + 1),
            cL.row = r.take k ↔ k = cL.row.length := by
          intro k hk
          have hk' : k ≤ r.length := Nat.lt_succ_iff.mp (List.mem_range.mp hk)
          constructor
          · intro h
            have hl := congrArg List.length h
            rw [List.length_take, Nat.min_eq_left hk'] at hl
            exact hl.symm
          · intro h
            subst h
            rw [← ht, List.take_left]
        -- Only `k = cL.row.length` contributes to the sum.
        have hsingle : ∀ (xs : List Nat) (k₀ : Nat) (v : Int),
            xs.Nodup → k₀ ∈ xs →
            (xs.map fun k => if k = k₀ then v else 0).sum = v := by
          intro xs k₀ v hnd hm
          induction xs with
          | nil => cases hm
          | cons y ys ihy =>
            simp only [List.nodup_cons] at hnd
            simp only [List.map_cons, List.sum_cons]
            rcases List.mem_cons.mp hm with heq | hmy
            · subst heq
              have hrest : (ys.map fun k => if k = k₀ then v else 0).sum = 0 := by
                apply List.sum_eq_zero
                intro z hz
                rw [List.mem_map] at hz
                rcases hz with ⟨k, hk, rfl⟩
                have hne : k ≠ k₀ := fun h => hnd.1 (h ▸ hk)
                simp [hne]
              simp [hrest]
            · have hne : y ≠ k₀ := fun h => hnd.1 (h ▸ hmy)
              simp [hne, ihy hnd.2 hmy]
        have hmap_eq :
            ((List.range (r.length + 1)).map fun k =>
              (if cL.row = r.take k then cL.weight else 0) * weight dR (r.drop k)) =
            ((List.range (r.length + 1)).map fun k =>
              if k = cL.row.length then cL.weight * weight dR (r.drop cL.row.length) else 0) := by
          apply List.map_congr_left
          intro k hk
          by_cases hkeq : k = cL.row.length
          · subst hkeq
            have hc : cL.row = r.take cL.row.length := (htake_eq _ hk).mpr rfl
            rw [if_pos hc, if_pos rfl]
          · have hc : cL.row ≠ r.take k := fun h => hkeq ((htake_eq _ hk).mp h)
            simp only [hkeq, hc, ↓reduceIte, Int.zero_mul]
        rw [hmap_eq, hsingle _ cL.row.length _ List.nodup_range hmem]
      · have hfalse : cL.row.isPrefixOf r = false := Bool.eq_false_iff.mpr hpref
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte, Int.mul_zero]
        symm
        apply List.sum_eq_zero
        intro z hz
        rw [List.mem_map] at hz
        rcases hz with ⟨k, _, rfl⟩
        have hne : cL.row ≠ r.take k := by
          intro h
          have hp : cL.row <+: r := h ▸ List.take_prefix k r
          exact hpref (List.isPrefixOf_iff_prefix.mpr hp)
        simp [hne]

/-- `join p dL dR` respects pointwise multiplicity equivalence in both arguments. -/
theorem join_congr_equiv (p : Pred) {dL₁ dL₂ dR₁ dR₂ : Delta}
    (hL : Equiv dL₁ dL₂) (hR : Equiv dR₁ dR₂) :
    Equiv (join p dL₁ dR₁) (join p dL₂ dR₂) := by
  intro r
  rw [weight_join_eq_sum_splits, weight_join_eq_sum_splits]
  cases test p r
  · rfl
  · simp only [↓reduceIte]
    congr 1
    apply List.map_congr_left
    intro k _
    rw [hL (r.take k), hR (r.drop k)]

/-- Compacting either input preserves join weights. -/
theorem join_compact_equiv (p : Pred) (dL dR : Delta) :
    Equiv (join p (compact dL) (compact dR)) (join p dL dR) :=
  join_congr_equiv p (fun r => weight_compact dL r) (fun r => weight_compact dR r)

/-- **Bilinear Join Delta Law on Deltas**:
`join p (dL₁ ++ dL₂) (dR₁ ++ dR₂) ≡ join p dL₁ dR₁ ++ join p dL₂ dR₁ ++ join p dL₁ dR₂ ++ join p dL₂ dR₂`. -/
theorem join_bilinear_equiv (p : Pred) (dL₁ dL₂ dR₁ dR₂ : Delta) :
    Equiv (join p (dL₁ ++ dL₂) (dR₁ ++ dR₂))
      (join p dL₁ dR₁ ++ join p dL₂ dR₁ ++ join p dL₁ dR₂ ++ join p dL₂ dR₂) := by
  intro r
  rw [weight_join_append_left, weight_join_append_right, weight_join_append_right]
  simp only [weight_append]
  omega

/-- Connection to batch `joinRows .inner p`: joining `ofTable l` and `ofTable r`
gives the exact row multiplicities of `joinRows .inner p l r`. -/
theorem weight_join_ofTable (p : Pred) (l r : Table) (x : Row) :
    weight (join p (ofTable l) (ofTable r)) x = ((joinRows .inner p l r).count x : Int) := by
  simp only [joinRows]
  induction l with
  | nil => simp [ofTable, join]
  | cons a as ih =>
    change weight (join p (Change.insert a :: ofTable as) (ofTable r)) x =
      (((a :: as).flatMap fun a => r.map (a ++ ·)).filter (test p)).count x
    simp only [join_cons_left, weight_append, List.flatMap_cons,
      List.filter_append, List.count_append, Int.natCast_add, ih]
    congr 1
    -- Match single left row `a` against `(r.map (a ++ ·)).filter (test p)`
    clear ih
    induction r with
    | nil => simp [ofTable, joinSingle]
    | cons b bs ihr =>
      change weight (joinSingle p (Change.insert a) (Change.insert b :: ofTable bs)) x =
        (((a ++ b) :: bs.map (a ++ ·)).filter (test p)).count x
      simp only [weight_joinSingle_cons, Change.insert, Int.one_mul,
        List.filter_cons]
      cases hp : test p (a ++ b)
      · simpa [Change.insert] using ihr
      · simp only [↓reduceIte, true_and, List.count_cons, Int.natCast_add]
        have ihr' : weight (joinSingle p { row := a, weight := 1 } (ofTable bs)) x =
            ((List.filter (test p) (List.map (fun x => a ++ x) bs)).count x : Int) := ihr
        rw [ihr']
        by_cases hrow : a ++ b = x
        · subst hrow; simp; omega
        · have hbeq : (a ++ b == x) = false := beq_false_of_ne hrow
          simp [hrow, hbeq]

end Delta

/-! ## Snapshot Inner Join & Incremental Maintenance -/

namespace Snapshot

/-- Inner join of two committed snapshots under predicate `p`. -/
def join (p : Pred) (sL sR : Snapshot) : Snapshot :=
  ⟨Delta.compact (Delta.join p sL.entries sR.entries)⟩

@[simp] theorem weight_join (p : Pred) (sL sR : Snapshot) (r : Row) :
    (join p sL sR).weight r = Delta.weight (Delta.join p sL.entries sR.entries) r := by
  simp [join, weight]

/-- Joining two valid snapshots produces a valid snapshot (all weights remain non-negative). -/
theorem valid_join (p : Pred) {sL sR : Snapshot} (hL : sL.Valid) (hR : sR.Valid) :
    (join p sL sR).Valid := by
  refine ⟨Delta.canonical_compact _, fun r => ?_⟩
  rw [weight_join, Delta.weight_join_eq_sum_splits]
  split
  · have hnn : ∀ (xs : List Nat) (f : Nat → Int),
        (∀ k ∈ xs, 0 ≤ f k) → 0 ≤ (xs.map f).sum := by
      intro xs f hf
      induction xs with
      | nil => simp
      | cons y ys ih =>
        simp only [List.map_cons, List.sum_cons]
        have hy := hf y (List.mem_cons_self ..)
        have hys := ih (fun k hk => hf k (List.mem_cons_of_mem y hk))
        omega
    apply hnn
    intro k _
    exact Int.mul_nonneg (hL.2 _) (hR.2 _)
  · omega

/-- **Batch Table Equivalence for `Snapshot.join`**:
Materializing `Snapshot.join p sL sR` matches `SummonDB.joinRows .inner p sL.toTable sR.toTable`. -/
theorem toTable_join_perm (p : Pred) {sL sR : Snapshot} (hL : sL.Valid) (hR : sR.Valid) :
    (join p sL sR).toTable.Perm (joinRows .inner p sL.toTable sR.toTable) := by
  rw [perm_iff_count_row]
  intro r
  have h1 := count_toTable (valid_join p hL hR) r
  rw [weight_join] at h1
  have hL_eq : Delta.Equiv sL.entries (Delta.ofTable sL.toTable) := by
    intro x
    rw [Delta.weight_ofTable, count_toTable hL x]
    rfl
  have hR_eq : Delta.Equiv sR.entries (Delta.ofTable sR.toTable) := by
    intro x
    rw [Delta.weight_ofTable, count_toTable hR x]
    rfl
  have h2 := Delta.join_congr_equiv p hL_eq hR_eq r
  have h3 := Delta.weight_join_ofTable p sL.toTable sR.toTable r
  exact Int.ofNat_inj.mp (h1.trans (h2.trans h3))

/-- **Bilinear Join Delta Law on Snapshots**:
`(sL + dL) ⋈_p (sR + dR) ≡ (sL ⋈_p sR) + (dL ⋈_p sR) + (sL ⋈_p dR) + (dL ⋈_p dR)`. -/
theorem join_apply_equiv (p : Pred) (sL sR : Snapshot) (dL dR : Delta) :
    (join p (sL.apply dL) (sR.apply dR)).Equiv
      ((join p sL sR).apply (Delta.joinDelta p sL sR dL dR)) := by
  intro r
  rw [weight_apply, weight_join, weight_join]
  simp only [apply, Delta.joinDelta]
  have h1 := Delta.join_compact_equiv p (sL.entries ++ dL) (sR.entries ++ dR) r
  have h2 := Delta.join_bilinear_equiv p sL.entries dL sR.entries dR r
  rw [h1, h2]
  simp only [Delta.weight_append]
  omega

/-- Applicability of the bilinear join delta whenever `dL` is applicable to `sL` and
`dR` is applicable to `sR`. -/
theorem applicable_joinDelta (p : Pred) {sL sR : Snapshot} {dL dR : Delta}
    (hL : dL.Applicable sL) (hR : dR.Applicable sR) :
    (Delta.joinDelta p sL sR dL dR).Applicable (join p sL sR) := by
  intro r
  have hEq := (join_apply_equiv p sL sR dL dR r).symm
  rw [weight_apply] at hEq
  rw [hEq]
  exact (valid_join p (apply_valid hL) (apply_valid hR)).2 r

/-- **Incremental Inner Join Soundness (Bag Equivalence)**:
Applying `Delta.joinDelta p sL sR dL dR` (including the cross term `dL ⋈_p dR`) to
`sL ⋈_p sR` produces a snapshot whose materialized table is bag-equivalent to
batch `joinRows .inner p` on the updated snapshots. -/
theorem join_incremental_perm (p : Pred) {sL sR : Snapshot} {dL dR : Delta}
    (hL : dL.Applicable sL) (hR : dR.Applicable sR) :
    ((join p sL sR).apply (Delta.joinDelta p sL sR dL dR)).toTable.Perm
      (joinRows .inner p (sL.apply dL).toTable (sR.apply dR).toTable) := by
  have hv1 : ((join p sL sR).apply (Delta.joinDelta p sL sR dL dR)).Valid :=
    apply_valid (applicable_joinDelta p hL hR)
  have hv2 : (join p (sL.apply dL) (sR.apply dR)).Valid :=
    valid_join p (apply_valid hL) (apply_valid hR)
  have hperm1 : ((join p sL sR).apply (Delta.joinDelta p sL sR dL dR)).toTable.Perm
      (join p (sL.apply dL) (sR.apply dR)).toTable :=
    (toTable_perm_iff_equiv hv1 hv2).mpr (fun r => (join_apply_equiv p sL sR dL dR r).symm)
  exact hperm1.trans (toTable_join_perm p (apply_valid hL) (apply_valid hR))

/-- **Counterexample to Omitting the Cross Term (`ΔL ⋈_p ΔR`)**:
When both `sL` and `sR` start empty and receive simultaneous matching inserts `[1]` and `[1]`,
the linear-only delta `(dL ⋈ sR) + (sL ⋈ dR)` is empty (weight 0 on `[1, 1]`), whereas
the true updated join `(sL + dL) ⋈ (sR + dR)` has weight 1 on `[1, 1]`. -/
theorem join_missing_cross_term_counterexample :
    ∃ (p : Pred) (sL sR : Snapshot) (dL dR : Delta),
      dL.Applicable sL ∧ dR.Applicable sR ∧
      ¬ ((join p sL sR).apply (Delta.join p dL sR.entries ++ Delta.join p sL.entries dR)).Equiv
          (join p (sL.apply dL) (sR.apply dR)) := by
  refine ⟨.eq (.col 0) (.col 1), Snapshot.empty, Snapshot.empty,
    Delta.insert [1], Delta.insert [1], ?_, ?_, ?_⟩
  · intro r; simp [Delta.weight_insert]; split <;> omega
  · intro r; simp [Delta.weight_insert]; split <;> omega
  · intro h
    have h11 := h [1, 1]
    have hLhs : ((join (.eq (.col 0) (.col 1)) Snapshot.empty Snapshot.empty).apply
        (Delta.join (.eq (.col 0) (.col 1)) (Delta.insert [1]) Snapshot.empty.entries ++
          Delta.join (.eq (.col 0) (.col 1)) Snapshot.empty.entries (Delta.insert [1]))).weight [1, 1] = 0 := by
      decide
    have hRhs : (join (.eq (.col 0) (.col 1))
        (Snapshot.empty.apply (Delta.insert [1]))
        (Snapshot.empty.apply (Delta.insert [1]))).weight [1, 1] = 1 := by
      decide
    rw [hLhs, hRhs] at h11
    omega

end Snapshot

/-! ## Stateful Incremental Inner Join View -/

/-- Executable incremental inner-join operator maintaining both input snapshots and the
materialized join output snapshot. -/
structure JoinView where
  pred : Pred
  left : Snapshot
  right : Snapshot
  output : Snapshot
  deriving Repr, DecidableEq, Hashable

namespace JoinView

/-- Initialize a `JoinView` from two committed input snapshots. -/
def init (p : Pred) (sL sR : Snapshot) : JoinView :=
  ⟨p, sL, sR, Snapshot.join p sL sR⟩

/-- Step the join view with simultaneous deltas `(dL, dR)`, emitting the exact output delta
(including the cross term `dL ⋈_p dR`). -/
def step (v : JoinView) (dL dR : Delta) : JoinView × Delta :=
  let outDelta := Delta.compact (Delta.joinDelta v.pred v.left v.right dL dR)
  let nextL := v.left.apply dL
  let nextR := v.right.apply dR
  let nextOut := v.output.apply outDelta
  (⟨v.pred, nextL, nextR, nextOut⟩, outDelta)

/-- Process a sequence of simultaneous `(dL, dR)` batches. -/
def stepList (v : JoinView) : List (Delta × Delta) → JoinView × Delta
  | [] => (v, [])
  | (dL, dR) :: rest =>
    let (v₁, out₁) := v.step dL dR
    let (v₂, out₂) := v₁.stepList rest
    (v₂, out₁ ++ out₂)

/-- Committed-boundary invariant for `JoinView`. -/
def Invariant (sL sR : Snapshot) (v : JoinView) : Prop :=
  v.left.Valid ∧ v.right.Valid ∧ v.output.Valid ∧
  v.left.Equiv sL ∧ v.right.Equiv sR ∧ v.output.Equiv (Snapshot.join v.pred sL sR)

theorem init_invariant (p : Pred) {sL sR : Snapshot} (hL : sL.Valid) (hR : sR.Valid) :
    (init p sL sR).Invariant sL sR :=
  ⟨hL, hR, Snapshot.valid_join p hL hR, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem step_invariant {sL sR : Snapshot} {v : JoinView} {dL dR : Delta}
    (hL : dL.Applicable sL) (hR : dR.Applicable sR) (hinv : v.Invariant sL sR) :
    (v.step dL dR).1.Invariant (sL.apply dL) (sR.apply dR) := by
  rcases hinv with ⟨hvL, hvR, hvO, heqL, heqR, heqO⟩
  have hAppL : dL.Applicable v.left := fun r => by rw [heqL r]; exact hL r
  have hAppR : dR.Applicable v.right := fun r => by rw [heqR r]; exact hR r
  have hDeltaEq : Delta.Equiv (Delta.joinDelta v.pred v.left v.right dL dR)
      (Delta.joinDelta v.pred sL sR dL dR) := by
    intro r
    simp only [Delta.joinDelta, Delta.weight_append]
    have h1 := Delta.join_congr_equiv v.pred (Delta.Equiv.refl dL) heqR r
    have h2 := Delta.join_congr_equiv v.pred heqL (Delta.Equiv.refl dR) r
    omega
  have hAppOut : (Delta.compact (Delta.joinDelta v.pred v.left v.right dL dR)).Applicable v.output := by
    intro r
    rw [heqO r, Delta.weight_compact, hDeltaEq r]
    exact Snapshot.applicable_joinDelta v.pred hL hR r
  refine ⟨Snapshot.apply_valid hAppL, Snapshot.apply_valid hAppR, Snapshot.apply_valid hAppOut,
    ?_, ?_, ?_⟩
  · intro r; simp [step, heqL r]
  · intro r; simp [step, heqR r]
  · intro r
    simp only [step, Snapshot.weight_apply, Delta.weight_compact, heqO r, hDeltaEq r]
    have hEq := (Snapshot.join_apply_equiv v.pred sL sR dL dR r).symm
    rwa [Snapshot.weight_apply] at hEq

/-- `JoinView.step` preserves exact bag equivalence with batch `joinRows .inner`. -/
theorem step_sound {sL sR : Snapshot} {v : JoinView} {dL dR : Delta}
    (hL : dL.Applicable sL) (hR : dR.Applicable sR) (hinv : v.Invariant sL sR) :
    (v.step dL dR).1.output.toTable.Perm
      (joinRows .inner v.pred (sL.apply dL).toTable (sR.apply dR).toTable) := by
  have hnext := step_invariant hL hR hinv
  have hvalL := Snapshot.apply_valid hL
  have hvalR := Snapshot.apply_valid hR
  have hperm := (Snapshot.toTable_perm_iff_equiv hnext.2.2.1
    (Snapshot.valid_join v.pred hvalL hvalR)).mpr hnext.2.2.2.2.2
  exact hperm.trans (Snapshot.toTable_join_perm v.pred hvalL hvalR)

/-- The emitted delta of `JoinView.step` is the exact pointwise difference between
the new and old join snapshots. -/
theorem step_delta_exact {sL sR : Snapshot} {v : JoinView} (dL dR : Delta)
    (hinv : v.Invariant sL sR) (r : Row) :
    Delta.weight (v.step dL dR).2 r =
      (Snapshot.join v.pred (sL.apply dL) (sR.apply dR)).weight r - v.output.weight r := by
  rcases hinv with ⟨_, _, _, heqL, heqR, heqO⟩
  have hDeltaEq : Delta.Equiv (Delta.joinDelta v.pred v.left v.right dL dR)
      (Delta.joinDelta v.pred sL sR dL dR) := by
    intro x
    simp only [Delta.joinDelta, Delta.weight_append]
    have h1 := Delta.join_congr_equiv v.pred (Delta.Equiv.refl dL) heqR x
    have h2 := Delta.join_congr_equiv v.pred heqL (Delta.Equiv.refl dR) x
    omega
  have hEq := Snapshot.join_apply_equiv v.pred sL sR dL dR r
  rw [Snapshot.weight_apply] at hEq
  simp only [step, Delta.weight_compact, hDeltaEq r, heqO r, hEq]
  omega

/-- Empty simultaneous batches emit no changes and preserve the join view. -/
theorem step_zero (v : JoinView) :
    (v.step [] []).2 = [] ∧ (v.step [] []).1.output.Equiv v.output := by
  have hnil : Delta.compact (Delta.joinDelta v.pred v.left v.right [] []) = [] := by
    rw [Delta.compact_eq_nil_iff]
    intro r
    simp [Delta.joinDelta, Delta.join]
    induction v.left.entries with
    | nil => simp
    | cons c cs ih => simp [ih]
  refine ⟨hnil, ?_⟩
  intro r
  simp [step, hnil]

end JoinView

/-! ## Incremental Keyed Anti-Join / Semi-Join via Match Counts

For `stream.anti-join-zero-count` and `stream.const-anti-join-count`:
a left row `a` is emitted by `joinRows .anti p L R` iff `matchCount p a R = 0`
(and by `joinRows .semi p L R` iff `matchCount p a R > 0`).
-/

namespace Snapshot

/-- Number of matching right-side row occurrences in snapshot `sR` for left row `a`. -/
def matchCount (p : Pred) (a : Row) (sR : Snapshot) : Int :=
  (sR.entries.map fun cR => if test p (a ++ cR.row) then cR.weight else 0).sum

/-- Keyed anti-join on committed snapshots: keeps each left row `a` with its multiplicity
iff `matchCount p a sR = 0`. -/
def antiJoin (p : Pred) (sL sR : Snapshot) : Snapshot :=
  ⟨sL.entries.filter fun cL => decide (matchCount p cL.row sR == 0)⟩

/-- Keyed semi-join on committed snapshots: keeps each left row `a` with its multiplicity
iff `0 < matchCount p a sR`. -/
def semiJoin (p : Pred) (sL sR : Snapshot) : Snapshot :=
  ⟨sL.entries.filter fun cL => decide (0 < matchCount p cL.row sR)⟩

private theorem matchCount_eq_filter_length (p : Pred) (a : Row) {sR : Snapshot} (hR : sR.Valid) :
    matchCount p a sR = ((sR.toTable.filter fun b => test p (a ++ b)).length : Int) := by
  have hpos : ∀ c ∈ sR.entries, 0 ≤ c.weight := by
    have h := (valid_iff_all_pos sR).mp hR
    intro c hc; have := h.2 c hc; omega
  unfold matchCount toTable
  generalize sR.entries = es at hpos ⊢
  induction es with
  | nil => simp
  | cons c cs ih =>
    have hc : 0 ≤ c.weight := hpos c (List.mem_cons_self ..)
    have hcs : ∀ e ∈ cs, 0 ≤ e.weight := fun e he => hpos e (List.mem_cons_of_mem c he)
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.filter_append,
      List.length_append, Int.natCast_add, ih hcs]
    congr 1
    simp only [Change.replicateRow]
    cases hp : test p (a ++ c.row)
    · have hf : (List.replicate c.weight.toNat c.row).filter (fun b => test p (a ++ b)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro b hb
        rw [List.mem_replicate] at hb
        simp [hb.2, hp]
      simp [hf]
    · have hf : (List.replicate c.weight.toNat c.row).filter (fun b => test p (a ++ b)) =
          List.replicate c.weight.toNat c.row := by
        rw [List.filter_eq_self]
        intro b hb
        rw [List.mem_replicate] at hb
        simp [hb.2, hp]
      simp [hf, Int.toNat_of_nonneg hc]

/-- `matchCount p a sR = 0` iff `sR.toTable` has no row matching `a` under `p`. -/
theorem matchCount_eq_zero_iff (p : Pred) (a : Row) {sR : Snapshot} (hR : sR.Valid) :
    matchCount p a sR = 0 ↔ (sR.toTable.filter fun b => test p (a ++ b)).isEmpty = true := by
  rw [matchCount_eq_filter_length p a hR, List.isEmpty_iff, ← List.length_eq_zero_iff]
  omega

/-- `0 < matchCount p a sR` iff `sR.toTable` has at least one row matching `a` under `p`. -/
theorem matchCount_pos_iff (p : Pred) (a : Row) {sR : Snapshot} (hR : sR.Valid) :
    0 < matchCount p a sR ↔ !(sR.toTable.filter fun b => test p (a ++ b)).isEmpty = true := by
  rw [matchCount_eq_filter_length p a hR]
  cases h : (sR.toTable.filter fun b => test p (a ++ b)).isEmpty
  · have hne : sR.toTable.filter (fun b => test p (a ++ b)) ≠ [] :=
      List.isEmpty_eq_false_iff.mp h
    have hpos : 0 < (sR.toTable.filter fun b => test p (a ++ b)).length :=
      List.length_pos_of_ne_nil hne
    constructor
    · intro _; decide
    · intro _; omega
  · have hnil : sR.toTable.filter (fun b => test p (a ++ b)) = [] :=
      List.isEmpty_iff.mp h
    rw [hnil]
    decide

/-- Incremental match-count update law: `matchCount p a (sR + dR) = matchCount p a sR + ΔmatchCount`. -/
def deltaMatchCount (p : Pred) (a : Row) (dR : Delta) : Int :=
  (dR.map fun cR => if test p (a ++ cR.row) then cR.weight else 0).sum

private theorem deltaMatchCount_append (p : Pred) (a : Row) (d₁ d₂ : Delta) :
    deltaMatchCount p a (d₁ ++ d₂) = deltaMatchCount p a d₁ + deltaMatchCount p a d₂ := by
  simp [deltaMatchCount, List.map_append, List.sum_append]

private theorem deltaMatchCount_addEntry (p : Pred) (a x : Row) (w : Int) (d : Delta) :
    deltaMatchCount p a (Delta.addEntry x w d) =
      (if test p (a ++ x) then w else 0) + deltaMatchCount p a d := by
  induction d with
  | nil =>
    unfold Delta.addEntry
    by_cases hw : w = 0
    · subst hw; simp [deltaMatchCount]
    · have hbeq : (w == 0) = false := beq_false_of_ne hw
      simp [hbeq, deltaMatchCount]
  | cons c cs ih =>
    unfold Delta.addEntry
    by_cases hcr : c.row = x
    · simp only [hcr, ↓reduceIte]
      by_cases hzero : c.weight + w = 0
      · have hbeq : (c.weight + w == 0) = true := beq_iff_eq.mpr hzero
        simp only [hbeq, ↓reduceIte, deltaMatchCount, List.map_cons, List.sum_cons, hcr]
        cases test p (a ++ x) <;> (simp; try omega)
      · have hbeq : (c.weight + w == 0) = false := beq_false_of_ne hzero
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, deltaMatchCount,
          List.map_cons, List.sum_cons, hcr]
        cases test p (a ++ x) <;> (simp; try omega)
    · simp only [hcr, ↓reduceIte]
      simp only [deltaMatchCount, List.map_cons, List.sum_cons] at ih ⊢
      omega

theorem deltaMatchCount_compact (p : Pred) (a : Row) (d : Delta) :
    deltaMatchCount p a (Delta.compact d) = deltaMatchCount p a d := by
  induction d with
  | nil => rfl
  | cons c cs ih =>
    change deltaMatchCount p a (Delta.addEntry c.row c.weight (Delta.compact cs)) =
      (if test p (a ++ c.row) then c.weight else 0) + deltaMatchCount p a cs
    rw [deltaMatchCount_addEntry, ih]

/-- Exact incremental update law for keyed match counts under right-side deltas. -/
theorem matchCount_apply (p : Pred) (a : Row) (sR : Snapshot) (dR : Delta) :
    matchCount p a (sR.apply dR) = matchCount p a sR + deltaMatchCount p a dR := by
  change deltaMatchCount p a (Delta.compact (sR.entries ++ dR)) =
    deltaMatchCount p a sR.entries + deltaMatchCount p a dR
  rw [deltaMatchCount_compact, deltaMatchCount_append]

end Snapshot

end SummonDB.Stream
