import SummonDB.Stream.Updates.Delta

namespace SummonDB.Stream

/-! ## Committed Snapshots and State Invariants -/

/-- A committed snapshot representing a finite bag of rows via canonical signed entries. -/
structure Snapshot where
  entries : Delta
  deriving Repr, DecidableEq, Hashable

namespace Snapshot

def empty : Snapshot := ⟨[]⟩

def ofTable (t : Table) : Snapshot :=
  ⟨Delta.compact (Delta.ofTable t)⟩

def weight (s : Snapshot) (r : Row) : Int :=
  Delta.weight s.entries r

def Equiv (s₁ s₂ : Snapshot) : Prop :=
  ∀ r, s₁.weight r = s₂.weight r

def sameWeights (s₁ s₂ : Snapshot) : Bool :=
  Delta.sameWeights s₁.entries s₂.entries

/-- State invariant at a committed boundary: canonical representation and
non-negative multiplicity for every row. -/
def Valid (s : Snapshot) : Prop :=
  Delta.Canonical s.entries ∧ ∀ r, 0 ≤ s.weight r

/-- Executable check for the snapshot state invariant. -/
def validBool (s : Snapshot) : Bool :=
  Delta.canonicalBool s.entries && s.entries.all fun c => decide (0 < c.weight)

/-- Apply a signed delta to a snapshot, consolidating into canonical form. -/
def apply (s : Snapshot) (d : Delta) : Snapshot :=
  ⟨Delta.compact (s.entries ++ d)⟩

/-- Materialize a committed snapshot into a SummonDB `Table`. -/
def toTable (s : Snapshot) : Table :=
  s.entries.flatMap Change.replicateRow

/-- Filter a committed snapshot using SummonDB's 3-valued `test p`. -/
def filter (p : Pred) (s : Snapshot) : Snapshot :=
  ⟨Delta.filterPred p s.entries⟩

/-- Total number of row occurrences in the snapshot. -/
def totalWeight (s : Snapshot) : Int :=
  Delta.totalWeight s.entries

end Snapshot

/-- A delta is applicable to snapshot `s` when applying it never produces a negative multiplicity. -/
def Delta.Applicable (d : Delta) (s : Snapshot) : Prop :=
  ∀ r, 0 ≤ s.weight r + Delta.weight d r

/-- Executable check that applying `d` to `s` maintains non-negative multiplicities. -/
def Delta.applicableBool (d : Delta) (s : Snapshot) : Bool :=
  (s.apply d).entries.all fun c => decide (0 < c.weight)

namespace Snapshot

@[simp] theorem weight_empty (r : Row) : empty.weight r = 0 := rfl

@[simp] theorem weight_ofTable (t : Table) (r : Row) :
    (ofTable t).weight r = (t.count r : Int) := by
  simp [ofTable, weight]

@[simp] theorem weight_apply (s : Snapshot) (d : Delta) (r : Row) :
    (s.apply d).weight r = s.weight r + Delta.weight d r := by
  simp [apply, weight]

@[simp] theorem weight_filter (p : Pred) (s : Snapshot) (r : Row) :
    (s.filter p).weight r = if test p r then s.weight r else 0 := by
  simp [filter, weight, Delta.weight_filterPred]

theorem sameWeights_iff_equiv (s₁ s₂ : Snapshot) :
    s₁.sameWeights s₂ = true ↔ s₁.Equiv s₂ :=
  Delta.sameWeights_iff_equiv s₁.entries s₂.entries

theorem valid_iff_all_pos (s : Snapshot) :
    s.Valid ↔ Delta.Canonical s.entries ∧ ∀ c ∈ s.entries, 0 < c.weight := by
  constructor
  · rintro ⟨hcan, hnn⟩
    refine ⟨hcan, ?_⟩
    intro c hc
    have hge : 0 ≤ c.weight := by
      have hw := Delta.weight_eq_of_canonical_mem hcan hc
      have := hnn c.row
      unfold weight at this
      omega
    have hnz : c.weight ≠ 0 := hcan.2 c hc
    omega
  · rintro ⟨hcan, hpos⟩
    refine ⟨hcan, ?_⟩
    intro r
    by_cases hmem : r ∈ s.entries.map Change.row
    · rw [List.mem_map] at hmem
      rcases hmem with ⟨c, hc, rfl⟩
      have hw := Delta.weight_eq_of_canonical_mem hcan hc
      have hp := hpos c hc
      unfold weight
      omega
    · unfold weight
      rw [Delta.weight_eq_zero_of_not_mem hmem]
      exact Int.le_refl 0

theorem validBool_iff_valid (s : Snapshot) :
    s.validBool = true ↔ s.Valid := by
  rw [valid_iff_all_pos]
  simp [validBool, Delta.canonicalBool_iff, List.all_eq_true]

theorem valid_empty : empty.Valid :=
  ⟨⟨List.nodup_nil, fun _ h => by cases h⟩, fun _ => by simp [empty, weight]⟩

theorem valid_ofTable (t : Table) : (ofTable t).Valid := by
  refine ⟨Delta.canonical_compact _, fun r => ?_⟩
  simp [ofTable, weight]

theorem apply_valid {s : Snapshot} {d : Delta} (hd : d.Applicable s) :
    (s.apply d).Valid := by
  refine ⟨Delta.canonical_compact _, fun r => ?_⟩
  rw [weight_apply]
  exact hd r

theorem apply_empty_equiv (s : Snapshot) : (s.apply []).Equiv s := by
  intro r
  simp

theorem apply_add_equiv (s : Snapshot) (d₁ d₂ : Delta) :
    ((s.apply d₁).apply d₂).Equiv (s.apply (d₁ ++ d₂)) := by
  intro r
  simp [Int.add_assoc]

theorem apply_retract_equiv (s : Snapshot) (d : Delta) :
    ((s.apply d).apply (Delta.neg d)).Equiv s := by
  intro r
  simp [Int.add_assoc, Int.add_right_neg]

theorem valid_filter (p : Pred) {s : Snapshot} (hs : s.Valid) :
    (s.filter p).Valid := by
  refine ⟨Delta.canonical_filterPred p hs.1, fun r => ?_⟩
  rw [weight_filter]
  split
  · exact hs.2 r
  · omega

/-! ### Executable Applicability and Exact Bag Materialization -/

theorem applicableBool_iff (d : Delta) (s : Snapshot) :
    d.applicableBool s = true ↔ d.Applicable s := by
  have hcan : Delta.Canonical (s.apply d).entries := Delta.canonical_compact _
  have hvalid : (s.apply d).Valid ↔ d.Applicable s := by
    constructor
    · intro h r
      have := h.2 r
      rwa [weight_apply] at this
    · exact apply_valid
  rw [← hvalid, valid_iff_all_pos]
  simp [Delta.applicableBool, hcan, List.all_eq_true]

private theorem count_flatMap_replicate (d : Delta) (hpos : ∀ c ∈ d, 0 ≤ c.weight) (r : Row) :
    ((d.flatMap Change.replicateRow).count r : Int) = Delta.weight d r := by
  induction d with
  | nil => rfl
  | cons c cs ih =>
    have hc : 0 ≤ c.weight := hpos c (List.mem_cons_self ..)
    have hcs : ∀ e ∈ cs, 0 ≤ e.weight := fun e he => hpos e (List.mem_cons_of_mem c he)
    simp only [List.flatMap_cons, List.count_append, Int.natCast_add, ih hcs, Delta.weight_cons]
    congr 1
    simp only [Change.replicateRow, List.count_replicate]
    by_cases hcr : c.row = r
    · subst hcr
      simp only [beq_self_eq_true, ↓reduceIte]
      exact Int.toNat_of_nonneg hc
    · have hbeq : (c.row == r) = false := beq_false_of_ne hcr
      simp [hcr, hbeq]

/-- For any valid snapshot, the row counts of `toTable` match its signed weights exactly. -/
theorem count_toTable {s : Snapshot} (hs : s.Valid) (r : Row) :
    ((s.toTable).count r : Int) = s.weight r := by
  have hpos : ∀ c ∈ s.entries, 0 ≤ c.weight := by
    have h := (valid_iff_all_pos s).mp hs
    intro c hc
    have := h.2 c hc
    omega
  exact count_flatMap_replicate s.entries hpos r

theorem perm_iff_count_row {t₁ t₂ : Table} :
    t₁.Perm t₂ ↔ ∀ r : Row, t₁.count r = t₂.count r := by
  rw [List.perm_iff_count]
  have h : ∀ (t : Table) (r : Row),
      @List.count Row instBEqOfDecidableEq r t = @List.count Row List.instBEq r t := by
    intro t r
    induction t with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.count_cons, ih]
      congr 1
      by_cases hxr : x = r
      · subst hxr; simp
      · have h1 : (@BEq.beq Row instBEqOfDecidableEq x r) = false := by
          simp [BEq.beq, hxr]
        have h2 : (@BEq.beq Row List.instBEq x r) = false := beq_false_of_ne hxr
        rw [h1, h2]
  simp [h]

/-- Round-trip materialization of a `Table` preserves exact bag semantics (`List.Perm`). -/
theorem toTable_ofTable_perm (t : Table) : (ofTable t).toTable.Perm t := by
  rw [perm_iff_count_row]
  intro r
  have h := count_toTable (valid_ofTable t) r
  rw [weight_ofTable] at h
  exact Int.ofNat_inj.mp h

/-- Two valid snapshots materialize to bag-equal tables iff they have identical weights. -/
theorem toTable_perm_iff_equiv {s₁ s₂ : Snapshot} (h₁ : s₁.Valid) (h₂ : s₂.Valid) :
    s₁.toTable.Perm s₂.toTable ↔ s₁.Equiv s₂ := by
  rw [perm_iff_count_row]
  constructor
  · intro h r
    rw [← count_toTable h₁ r, ← count_toTable h₂ r]
    exact congrArg (fun n : Nat => (n : Int)) (h r)
  · intro h r
    have hr := h r
    rw [← count_toTable h₁ r, ← count_toTable h₂ r] at hr
    exact Int.ofNat_inj.mp hr

theorem applicable_diffTable (old new : Table) :
    (Delta.diffTable old new).Applicable (ofTable old) := by
  intro r
  simp [Delta.diffTable]
  omega

theorem apply_diffTable_perm (old new : Table) :
    ((ofTable old).apply (Delta.diffTable old new)).toTable.Perm new := by
  have hval : ((ofTable old).apply (Delta.diffTable old new)).Valid :=
    apply_valid (applicable_diffTable old new)
  rw [perm_iff_count_row]
  intro r
  have h := count_toTable hval r
  simp only [weight_apply, weight_ofTable, Delta.weight_diffTable] at h
  have hEq : (((ofTable old).apply (Delta.diffTable old new)).toTable.count r : Int) = (new.count r : Int) := by
    omega
  exact Int.ofNat_inj.mp hEq

theorem applicable_delete_iff {s : Snapshot} (hs : s.Valid) (r : Row) :
    (Delta.delete r).Applicable s ↔ 1 ≤ s.weight r := by
  constructor
  · intro h
    have hr := h r
    simp [Delta.weight_delete] at hr
    omega
  · intro h x
    simp only [Delta.weight_delete]
    by_cases hrx : r = x
    · subst hrx; simp; omega
    · simp only [hrx, ↓reduceIte, Int.add_zero]
      exact hs.2 x

theorem applicable_upsert_iff {s : Snapshot} (hs : s.Valid) (old new : Row) :
    (Delta.upsert old new).Applicable s ↔ old = new ∨ 1 ≤ s.weight old := by
  constructor
  · intro h
    by_cases heq : old = new
    · exact Or.inl heq
    · right
      have ho := h old
      simp only [Delta.weight_upsert, ↓reduceIte] at ho
      have hne : new ≠ old := Ne.symm heq
      simp only [hne, ↓reduceIte] at ho
      omega
  · rintro (rfl | hge) x
    · simp only [Delta.weight_upsert]
      have hx := hs.2 x
      split <;> omega
    · simp only [Delta.weight_upsert]
      by_cases hox : old = x
      · subst hox
        by_cases hnx : new = old <;> simp [hnx] <;> omega
      · have hx := hs.2 x
        by_cases hnx : new = x <;> simp [hox, hnx] <;> omega

/-- Deleting one copy of a duplicated row reduces its multiplicity by 1 while keeping it live. -/
theorem delete_duplicate_perm (r : Row) (rest : Table) :
    ((ofTable (r :: r :: rest)).apply (Delta.delete r)).toTable.Perm (r :: rest) := by
  have happ : (Delta.delete r).Applicable (ofTable (r :: r :: rest)) := by
    rw [applicable_delete_iff (valid_ofTable _)]
    simp
    omega
  have hval := apply_valid happ
  rw [perm_iff_count_row]
  intro x
  have h := count_toTable hval x
  simp only [weight_apply, weight_ofTable, Delta.weight_delete, List.count_cons] at h
  have hEq : (((ofTable (r :: r :: rest)).apply (Delta.delete r)).toTable.count x : Int) =
      ((r :: rest).count x : Int) := by
    simp only [List.count_cons]
    by_cases hrx : r = x
    · subst hrx; simp at h ⊢; omega
    · have hbeq : (r == x) = false := beq_false_of_ne hrx
      simp [hrx, hbeq] at h ⊢
      omega
  exact Int.ofNat_inj.mp hEq

/-- Negative witness: deleting two copies from a single-copy snapshot violates `Applicable`. -/
theorem delete_underflow_not_applicable (r : Row) :
    ¬ (Delta.singleton r (-2)).Applicable (ofTable [r]) := by
  intro h
  have hr := h r
  simp [Delta.weight_singleton] at hr

end Snapshot

end SummonDB.Stream
