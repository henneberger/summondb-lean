import Mathlib.Data.List.Perm.Basic
import SummonDB.DAG.Evaluation
import SummonDB.Semantics.Predicates

namespace SummonDB.Stream

/-!
# Executable Signed Multiplicity Updates, Snapshots, and Incremental Filter

Defines the initial streaming and incremental execution foundation on top of
SummonDB's existing `Row`, `Table`, `DB`, `Pred`, `test`, `DAG.Node.exec`, and
`DAG.eval` semantics:

1. **Signed Multiplicity Updates (`Change`, `Delta`)**:
   Executable finite batches of signed row multiplicities (`Int`), supporting
   insertions, deletions, upserts, negation/retraction, scaling, table diffs,
   canonical consolidation (`Delta.compact`), and verified decidable weight
   equivalence (`Delta.sameWeights`).
2. **Committed Snapshots and State Invariants (`Snapshot`, `DBSnapshot`)**:
   Canonical non-negative signed collections representing committed bag states,
   with executable invariant checks (`Snapshot.validBool`, `Delta.applicableBool`),
   exact bag materialization (`Snapshot.toTable`), and preservation proofs.
3. **Delivery Guarantees and Replay Boundaries (`Delivery`, `Batch`, `Boundary`)**:
   Explicit delivery assumptions with idempotent batch-ID deduplication for
   at-least-once replay and a counterexample demonstrating why raw replay without
   deduplication fails.
4. **Incremental Filter Correctness (`Delta.filter`, `Snapshot.filter`, `FilterView`)**:
   Executable incremental filtering using SummonDB's 3-valued `test`, proofs of
   linearity, invariant preservation, batching/retraction laws, and exact bag
   equivalence (`List.Perm`) with batch `Table.filter (test p)`, `DAG.Node.exec`,
   and `DAG.eval`.
-/

/-! ## Signed Multiplicity Entries and Deltas -/

/-- A single signed multiplicity update for a row.
Positive weights insert copies, negative weights retract copies, and zero is a no-op. -/
structure Change where
  row : Row
  weight : Int
  deriving Repr, DecidableEq, Hashable

namespace Change

def insert (r : Row) : Change := ⟨r, 1⟩
def delete (r : Row) : Change := ⟨r, -1⟩
def neg (c : Change) : Change := ⟨c.row, -c.weight⟩
def scale (k : Int) (c : Change) : Change := ⟨c.row, k * c.weight⟩

/-- Materialize a positive-weight entry as repeated copies of its row. -/
def replicateRow (c : Change) : Table :=
  List.replicate c.weight.toNat c.row

end Change

/-- An executable finite batch of signed multiplicity updates. -/
abbrev Delta := List Change

namespace Delta

def empty : Delta := []
def singleton (r : Row) (w : Int) : Delta := [⟨r, w⟩]
def insert (r : Row) : Delta := [Change.insert r]
def delete (r : Row) : Delta := [Change.delete r]
def upsert (old new : Row) : Delta := [Change.delete old, Change.insert new]
def ofTable (t : Table) : Delta := t.map Change.insert
def retractTable (t : Table) : Delta := t.map Change.delete
def add (d₁ d₂ : Delta) : Delta := d₁ ++ d₂
def neg (d : Delta) : Delta := d.map Change.neg
def sub (d₁ d₂ : Delta) : Delta := d₁ ++ d₂.neg
def scale (k : Int) (d : Delta) : Delta := d.map (Change.scale k)

/-- Net integer multiplicity of row `r` in a finite delta. -/
def weight : Delta → Row → Int
  | [], _ => 0
  | c :: cs, r => (if c.row = r then c.weight else 0) + weight cs r

/-- Net total row-count change across all entries in a delta. -/
def totalWeight : Delta → Int
  | [] => 0
  | c :: cs => c.weight + totalWeight cs

/-- Insert `(r, w)` into a delta, coalescing matching rows and dropping zeros. -/
def addEntry (r : Row) (w : Int) : Delta → Delta
  | [] => if w == 0 then [] else [⟨r, w⟩]
  | c :: cs =>
    if c.row = r then
      let w' := c.weight + w
      if w' == 0 then cs else ⟨r, w'⟩ :: cs
    else
      c :: addEntry r w cs

/-- Consolidate duplicate row keys and remove zero-weight entries. -/
def compact : Delta → Delta
  | [] => []
  | c :: cs => addEntry c.row c.weight (compact cs)

/-- Finite consolidated delta taking table `old` to table `new`. -/
def diffTable (old new : Table) : Delta :=
  compact (ofTable new ++ retractTable old)

/-- Filter a signed delta using SummonDB's 3-valued predicate semantics `test p`. -/
def filterPred (p : Pred) (d : Delta) : Delta :=
  d.filter fun c => test p c.row

/-- Pointwise multiplicity equivalence of two deltas. -/
def Equiv (d₁ d₂ : Delta) : Prop :=
  ∀ r, weight d₁ r = weight d₂ r

/-- Executable test for pointwise multiplicity equivalence. -/
def sameWeights (d₁ d₂ : Delta) : Bool :=
  (compact (d₁ ++ neg d₂)).isEmpty

/-- Canonical form: each row appears at most once and every retained weight is nonzero. -/
def Canonical (d : Delta) : Prop :=
  (d.map Change.row).Nodup ∧ ∀ c ∈ d, c.weight ≠ 0

/-- Executable check for canonical form. -/
def canonicalBool : Delta → Bool
  | [] => true
  | c :: cs => (c.weight != 0) && !(cs.map Change.row).contains c.row && canonicalBool cs

/-! ### Weight Laws -/

@[simp] theorem weight_nil (r : Row) : weight [] r = 0 := rfl
@[simp] theorem weight_empty (r : Row) : weight empty r = 0 := rfl

@[simp] theorem weight_cons (c : Change) (cs : Delta) (r : Row) :
    weight (c :: cs) r = (if c.row = r then c.weight else 0) + weight cs r := rfl

theorem weight_singleton (x r : Row) (w : Int) :
    weight (singleton x w) r = if x = r then w else 0 := by
  simp [singleton, weight]

theorem weight_insert (x r : Row) :
    weight (insert x) r = if x = r then 1 else 0 := by
  simp [insert, Change.insert, weight]

theorem weight_delete (x r : Row) :
    weight (delete x) r = if x = r then -1 else 0 := by
  simp [delete, Change.delete, weight]

theorem weight_upsert (old new r : Row) :
    weight (upsert old new) r = (if old = r then -1 else 0) + (if new = r then 1 else 0) := by
  simp [upsert, Change.delete, Change.insert, weight]

@[simp] theorem weight_append (d₁ d₂ : Delta) (r : Row) :
    weight (d₁ ++ d₂) r = weight d₁ r + weight d₂ r := by
  induction d₁ with
  | nil => simp [weight]
  | cons c cs ih =>
    simp [weight, ih, Int.add_assoc]

@[simp] theorem weight_add (d₁ d₂ : Delta) (r : Row) :
    weight (add d₁ d₂) r = weight d₁ r + weight d₂ r :=
  weight_append d₁ d₂ r

@[simp] theorem weight_neg (d : Delta) (r : Row) :
    weight (neg d) r = -weight d r := by
  induction d with
  | nil => rfl
  | cons c cs ih =>
    change weight (Change.neg c :: neg cs) r = -weight (c :: cs) r
    simp only [Change.neg, weight_cons, ih]
    split <;> omega

@[simp] theorem weight_sub (d₁ d₂ : Delta) (r : Row) :
    weight (sub d₁ d₂) r = weight d₁ r - weight d₂ r := by
  simp [sub, Int.sub_eq_add_neg]

@[simp] theorem weight_scale (k : Int) (d : Delta) (r : Row) :
    weight (scale k d) r = k * weight d r := by
  induction d with
  | nil => simp [scale, weight]
  | cons c cs ih =>
    change weight (Change.scale k c :: scale k cs) r = k * weight (c :: cs) r
    simp only [Change.scale, weight_cons, ih]
    split <;> simp [Int.mul_add]

theorem weight_flatten (ds : List Delta) (r : Row) :
    weight ds.flatten r = (ds.map fun d => weight d r).sum := by
  induction ds with
  | nil => rfl
  | cons d rest ih =>
    simp [List.flatten_cons, weight_append, ih]

@[simp] theorem weight_ofTable (t : Table) (r : Row) :
    weight (ofTable t) r = (t.count r : Int) := by
  induction t with
  | nil => rfl
  | cons x xs ih =>
    change weight (Change.insert x :: ofTable xs) r = ((x :: xs).count r : Int)
    simp only [Change.insert, weight_cons, ih, List.count_cons]
    by_cases h : x = r
    · subst h; simp; omega
    · have hbeq : (x == r) = false := beq_false_of_ne h
      simp [h, hbeq]

@[simp] theorem weight_retractTable (t : Table) (r : Row) :
    weight (retractTable t) r = -(t.count r : Int) := by
  induction t with
  | nil => rfl
  | cons x xs ih =>
    change weight (Change.delete x :: retractTable xs) r = -((x :: xs).count r : Int)
    simp only [Change.delete, weight_cons, ih, List.count_cons]
    by_cases h : x = r
    · subst h; simp
    · have hbeq : (x == r) = false := beq_false_of_ne h
      simp [h, hbeq]

theorem weight_eq_zero_of_not_mem {d : Delta} {r : Row}
    (h : r ∉ d.map Change.row) : weight d r = 0 := by
  induction d with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have hne : c.row ≠ r := Ne.symm h.1
    simp [weight_cons, hne, ih h.2]

/-! ### Total Weight Laws -/

@[simp] theorem totalWeight_nil : totalWeight [] = 0 := rfl

@[simp] theorem totalWeight_append (d₁ d₂ : Delta) :
    totalWeight (d₁ ++ d₂) = totalWeight d₁ + totalWeight d₂ := by
  induction d₁ with
  | nil => simp [totalWeight]
  | cons c cs ih => simp [totalWeight, ih, Int.add_assoc]

@[simp] theorem totalWeight_neg (d : Delta) :
    totalWeight (neg d) = -totalWeight d := by
  induction d with
  | nil => rfl
  | cons c cs ih =>
    change totalWeight (Change.neg c :: neg cs) = -totalWeight (c :: cs)
    simp only [Change.neg, totalWeight, ih]
    omega

@[simp] theorem totalWeight_upsert (old new : Row) :
    totalWeight (upsert old new) = 0 := by
  simp [upsert, Change.delete, Change.insert, totalWeight]

@[simp] theorem totalWeight_ofTable (t : Table) :
    totalWeight (ofTable t) = (t.length : Int) := by
  induction t with
  | nil => rfl
  | cons x xs ih =>
    change totalWeight (Change.insert x :: ofTable xs) = ((x :: xs).length : Int)
    simp only [Change.insert, totalWeight, ih, List.length_cons]
    omega

/-! ### Consolidation and Canonical Invariant Laws -/

theorem weight_addEntry (x : Row) (w : Int) (d : Delta) (r : Row) :
    weight (addEntry x w d) r = (if x = r then w else 0) + weight d r := by
  induction d with
  | nil =>
    unfold addEntry
    by_cases hw : w = 0
    · subst hw; simp [weight]
    · have hbeq : (w == 0) = false := beq_false_of_ne hw
      simp [hbeq, weight]
  | cons c cs ih =>
    unfold addEntry
    by_cases hcr : c.row = x
    · simp only [hcr, ↓reduceIte]
      by_cases hzero : c.weight + w = 0
      · have hbeq : (c.weight + w == 0) = true := beq_iff_eq.mpr hzero
        simp only [hbeq, ↓reduceIte, weight_cons, hcr]
        by_cases hxr : x = r
        · subst hxr; simp; omega
        · simp [hxr]
      · have hbeq : (c.weight + w == 0) = false := beq_false_of_ne hzero
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, weight_cons, hcr]
        by_cases hxr : x = r
        · subst hxr; simp; omega
        · simp [hxr]
    · simp only [hcr, ↓reduceIte, weight_cons, ih]
      omega

@[simp] theorem weight_compact (d : Delta) (r : Row) :
    weight (compact d) r = weight d r := by
  induction d with
  | nil => rfl
  | cons c cs ih =>
    simp [compact, weight_addEntry, ih]

@[simp] theorem weight_diffTable (old new : Table) (r : Row) :
    weight (diffTable old new) r = (new.count r : Int) - (old.count r : Int) := by
  simp [diffTable, Int.sub_eq_add_neg]

private theorem mem_map_row_addEntry {x y : Row} {w : Int} {d : Delta}
    (h : y ∈ (addEntry x w d).map Change.row) :
    y = x ∨ y ∈ d.map Change.row := by
  induction d with
  | nil =>
    unfold addEntry at h
    split at h
    · simp at h
    · simp at h; exact Or.inl h
  | cons c cs ih =>
    unfold addEntry at h
    by_cases hcr : c.row = x
    · simp only [hcr, ↓reduceIte] at h
      split at h
      · exact Or.inr (List.mem_cons_of_mem c.row h)
      · simp only [List.map_cons, List.mem_cons] at h
        rcases h with rfl | h'
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem c.row h')
    · simp only [hcr, ↓reduceIte, List.map_cons, List.mem_cons] at h
      rcases h with rfl | h'
      · exact Or.inr (List.mem_cons_self ..)
      · rcases ih h' with rfl | hmem
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem c.row hmem)

theorem canonical_addEntry (x : Row) (w : Int) {d : Delta} (hd : Canonical d) :
    Canonical (addEntry x w d) := by
  rcases hd with ⟨hnodup, hnz⟩
  induction d with
  | nil =>
    unfold addEntry
    by_cases hw : w = 0
    · subst hw; simp [Canonical]
    · have hbeq : (w == 0) = false := beq_false_of_ne hw
      simp [hbeq, Canonical, hw]
  | cons c cs ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rcases hnodup with ⟨hcnot, hcsnodup⟩
    have hcsnz : ∀ e ∈ cs, e.weight ≠ 0 := fun e he => hnz e (List.mem_cons_of_mem c he)
    unfold addEntry
    by_cases hcr : c.row = x
    · simp only [hcr, ↓reduceIte]
      by_cases hzero : c.weight + w = 0
      · have hbeq : (c.weight + w == 0) = true := beq_iff_eq.mpr hzero
        simp only [hbeq, ↓reduceIte]
        exact ⟨hcsnodup, hcsnz⟩
      · have hbeq : (c.weight + w == 0) = false := beq_false_of_ne hzero
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        refine ⟨?_, ?_⟩
        · simp only [List.map_cons, List.nodup_cons]
          exact ⟨hcr ▸ hcnot, hcsnodup⟩
        · intro e he
          simp only [List.mem_cons] at he
          rcases he with rfl | he'
          · exact hzero
          · exact hcsnz e he'
    · simp only [hcr, ↓reduceIte]
      rcases ih hcsnodup hcsnz with ⟨hnodup', hnz'⟩
      refine ⟨?_, ?_⟩
      · simp only [List.map_cons, List.nodup_cons]
        refine ⟨?_, hnodup'⟩
        intro hmem
        rcases mem_map_row_addEntry hmem with hEq | hIn
        · exact hcr hEq
        · exact hcnot hIn
      · intro e he
        simp only [List.mem_cons] at he
        rcases he with rfl | he'
        · exact hnz e (List.mem_cons_self ..)
        · exact hnz' e he'

theorem canonical_compact (d : Delta) : Canonical (compact d) := by
  induction d with
  | nil => exact ⟨List.nodup_nil, fun _ h => by cases h⟩
  | cons c cs ih => exact canonical_addEntry c.row c.weight ih

theorem canonicalBool_iff (d : Delta) : canonicalBool d = true ↔ Canonical d := by
  induction d with
  | nil => simp [canonicalBool, Canonical]
  | cons c cs ih =>
    simp only [canonicalBool, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true',
      ih, Canonical, List.map_cons, List.nodup_cons]
    have hcont : (cs.map Change.row).contains c.row = false ↔ c.row ∉ cs.map Change.row := by
      rw [← Bool.not_eq_true, List.contains_iff_mem]
    rw [hcont]
    constructor
    · rintro ⟨⟨hnz, hnot⟩, ⟨hnodup, hcsnz⟩⟩
      refine ⟨⟨hnot, hnodup⟩, ?_⟩
      intro e he
      rcases List.mem_cons.mp he with rfl | he'
      · exact hnz
      · exact hcsnz e he'
    · rintro ⟨⟨hnot, hnodup⟩, hall⟩
      exact ⟨⟨hall c (List.mem_cons_self ..), hnot⟩,
        ⟨hnodup, fun e he => hall e (List.mem_cons_of_mem c he)⟩⟩

theorem weight_eq_of_canonical_mem {d : Delta} (hd : Canonical d) {c : Change} (hc : c ∈ d) :
    weight d c.row = c.weight := by
  rcases hd with ⟨hnodup, hnz⟩
  induction d with
  | nil => cases hc
  | cons a as ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rcases List.mem_cons.mp hc with rfl | hmem
    · simp [weight_cons, weight_eq_zero_of_not_mem hnodup.1]
    · have hne : a.row ≠ c.row := by
        intro hEq
        exact hnodup.1 (hEq ▸ List.mem_map_of_mem hmem)
      have htail := ih hmem hnodup.2 (fun e he => hnz e (List.mem_cons_of_mem a he))
      simp [weight_cons, hne, htail]

theorem compact_eq_nil_iff (d : Delta) : compact d = [] ↔ ∀ r, weight d r = 0 := by
  constructor
  · intro h r
    rw [← weight_compact, h]
    rfl
  · intro h
    cases hc : compact d with
    | nil => rfl
    | cons a as =>
      have hcan : Canonical (a :: as) := hc ▸ canonical_compact d
      have hw : weight (a :: as) a.row = a.weight :=
        weight_eq_of_canonical_mem hcan (List.mem_cons_self ..)
      have hzero : weight (a :: as) a.row = 0 := by
        rw [← hc, weight_compact]
        exact h a.row
      have hnz : a.weight ≠ 0 := hcan.2 a (List.mem_cons_self ..)
      exact absurd (hw.symm.trans hzero) hnz

theorem sameWeights_iff_equiv (d₁ d₂ : Delta) :
    sameWeights d₁ d₂ = true ↔ Equiv d₁ d₂ := by
  unfold sameWeights Equiv
  rw [List.isEmpty_iff, compact_eq_nil_iff]
  constructor
  · intro h r
    have hr := h r
    simp only [weight_append, weight_neg] at hr
    omega
  · intro h r
    simp only [weight_append, weight_neg, h r]
    omega

theorem Equiv.refl (d : Delta) : Equiv d d := fun _ => rfl
theorem Equiv.symm {d₁ d₂ : Delta} (h : Equiv d₁ d₂) : Equiv d₂ d₁ := fun r => (h r).symm
theorem Equiv.trans {d₁ d₂ d₃ : Delta} (h₁ : Equiv d₁ d₂) (h₂ : Equiv d₂ d₃) : Equiv d₁ d₃ :=
  fun r => (h₁ r).trans (h₂ r)

/-- No-op upsert (`old = new`) consolidates to the empty delta. -/
theorem upsert_self_compact (r : Row) : compact (upsert r r) = [] := by
  rw [compact_eq_nil_iff]
  intro x
  simp [weight_upsert]
  split <;> omega

/-- Adding a delta and its retraction consolidates to the empty delta. -/
theorem add_neg_compact (d : Delta) : compact (d ++ neg d) = [] := by
  rw [compact_eq_nil_iff]
  intro r
  simp

/-! ### Incremental Filter Laws on Deltas -/

theorem filterPred_cons (p : Pred) (c : Change) (cs : Delta) :
    filterPred p (c :: cs) = if test p c.row then c :: filterPred p cs else filterPred p cs :=
  List.filter_cons

theorem weight_filterPred (p : Pred) (d : Delta) (r : Row) :
    weight (filterPred p d) r = if test p r then weight d r else 0 := by
  induction d with
  | nil => simp [filterPred, weight]
  | cons c cs ih =>
    rw [filterPred_cons]
    cases hpc : test p c.row
    · simp only [Bool.false_eq_true, ↓reduceIte, ih, weight_cons]
      by_cases hcr : c.row = r
      · subst hcr; simp [hpc]
      · simp [hcr]
    · simp only [↓reduceIte, weight_cons, ih]
      by_cases hcr : c.row = r
      · subst hcr; simp [hpc]
      · simp [hcr]

theorem filterPred_add_equiv (p : Pred) (d₁ d₂ : Delta) :
    Equiv (filterPred p (d₁ ++ d₂)) (filterPred p d₁ ++ filterPred p d₂) := by
  intro r
  simp only [weight_filterPred, weight_append]
  cases test p r <;> simp

theorem filterPred_neg_equiv (p : Pred) (d : Delta) :
    Equiv (filterPred p (neg d)) (neg (filterPred p d)) := by
  intro r
  simp only [weight_filterPred, weight_neg]
  cases test p r <;> simp

theorem filterPred_compact_equiv (p : Pred) (d : Delta) :
    Equiv (filterPred p (compact d)) (filterPred p d) := by
  intro r
  simp [weight_filterPred]

theorem canonical_filterPred (p : Pred) {d : Delta} (hd : Canonical d) :
    Canonical (filterPred p d) := by
  rcases hd with ⟨hnodup, hnz⟩
  induction d with
  | nil => exact ⟨List.nodup_nil, fun _ h => by cases h⟩
  | cons c cs ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    have hcs := ih hnodup.2 (fun e he => hnz e (List.mem_cons_of_mem c he))
    rw [filterPred_cons]
    cases test p c.row
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact hcs
    · simp only [↓reduceIte]
      refine ⟨?_, ?_⟩
      · simp only [List.map_cons, List.nodup_cons]
        refine ⟨?_, hcs.1⟩
        intro hmem
        rw [List.mem_map] at hmem
        rcases hmem with ⟨e, he, herow⟩
        have hecs : e ∈ cs := (List.mem_filter.mp he).1
        exact hnodup.1 (herow ▸ List.mem_map_of_mem hecs)
      · intro e he
        rcases List.mem_cons.mp he with rfl | he'
        · exact hnz e (List.mem_cons_self ..)
        · exact hcs.2 e he'

theorem filterPred_const_true (d : Delta) : filterPred (.const true) d = d := by
  induction d with
  | nil => rfl
  | cons c cs ih => simp [filterPred, test, Pred.eval, Truth.accept, ih]

theorem filterPred_const_false (d : Delta) : filterPred (.const false) d = [] := by
  induction d with
  | nil => rfl
  | cons c cs ih => simp [filterPred, test, Pred.eval, Truth.accept, ih]

theorem filterPred_and (a b : Pred) (d : Delta) :
    filterPred (.and a b) d = filterPred b (filterPred a d) := by
  induction d with
  | nil => rfl
  | cons c cs ih =>
    rw [filterPred_cons, filterPred_cons, test_and, ih]
    cases test a c.row
    · simp
    · simp only [Bool.true_and, ↓reduceIte, filterPred_cons]

end Delta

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
  simp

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

private theorem perm_iff_count_row {t₁ t₂ : Table} :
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

/-! ## Delivery Guarantees, Batches, and Replay Boundaries -/

/-- Declared stream delivery guarantee. Never assume exactly-once unconditionally. -/
inductive Delivery where
  | atMostOnce
  | atLeastOnce
  | exactlyOnce
  deriving Repr, DecidableEq, Hashable

/-- A committed delta tagged with a logical batch identifier. -/
structure Batch where
  id : Nat
  delta : Delta
  deriving Repr, DecidableEq, Hashable

/-- Committed boundary state pairing a snapshot with the set of applied batch IDs. -/
structure Boundary where
  snapshot : Snapshot
  committed : List Nat := []
  deriving Repr, DecidableEq, Hashable

namespace Boundary

def empty : Boundary := ⟨Snapshot.empty, []⟩

def ofTable (t : Table) : Boundary := ⟨Snapshot.ofTable t, []⟩

/-- Boundary state invariant: snapshot is valid and committed batch IDs have no duplicates. -/
def Valid (st : Boundary) : Prop :=
  st.snapshot.Valid ∧ st.committed.Nodup

/-- Unconditional batch application (sound only when duplicates are ruled out externally). -/
def applyRaw (st : Boundary) (b : Batch) : Boundary :=
  ⟨st.snapshot.apply b.delta, b.id :: st.committed⟩

/-- Deduplicated batch application safe under at-least-once replay of already-committed IDs. -/
def applyDedup (st : Boundary) (b : Batch) : Boundary :=
  if st.committed.contains b.id then st
  else ⟨st.snapshot.apply b.delta, b.id :: st.committed⟩

/-- Dispatch batch application according to declared delivery semantics. -/
def applyFor (mode : Delivery) (st : Boundary) (b : Batch) : Boundary :=
  match mode with
  | .exactlyOnce | .atMostOnce => st.applyRaw b
  | .atLeastOnce => st.applyDedup b

def applyDedupList (st : Boundary) (bs : List Batch) : Boundary :=
  bs.foldl applyDedup st

def applyRawList (st : Boundary) (bs : List Batch) : Boundary :=
  bs.foldl applyRaw st

theorem valid_empty : empty.Valid :=
  ⟨Snapshot.valid_empty, List.nodup_nil⟩

theorem valid_ofTable (t : Table) : (ofTable t).Valid :=
  ⟨Snapshot.valid_ofTable t, List.nodup_nil⟩

theorem applyDedup_mem {st : Boundary} {b : Batch} (h : b.id ∈ st.committed) :
    st.applyDedup b = st := by
  have hc : st.committed.contains b.id = true := List.contains_iff_mem.mpr h
  unfold applyDedup
  rw [hc]
  rfl

theorem applyDedup_fresh {st : Boundary} {b : Batch} (h : b.id ∉ st.committed) :
    st.applyDedup b = ⟨st.snapshot.apply b.delta, b.id :: st.committed⟩ := by
  have hc : st.committed.contains b.id = false := by
    rw [← Bool.not_eq_true, List.contains_iff_mem]
    exact h
  unfold applyDedup
  rw [hc]
  rfl

/-- Replay idempotence under at-least-once delivery with batch-ID tracking. -/
theorem applyDedup_replay (st : Boundary) (b : Batch) :
    (st.applyDedup b).applyDedup b = st.applyDedup b := by
  by_cases h : b.id ∈ st.committed
  · rw [applyDedup_mem h, applyDedup_mem h]
  · rw [applyDedup_fresh h]
    exact applyDedup_mem (List.mem_cons_self ..)

theorem applyDedup_valid {st : Boundary} {b : Batch}
    (hst : st.Valid) (happ : b.id ∉ st.committed → b.delta.Applicable st.snapshot) :
    (st.applyDedup b).Valid := by
  by_cases h : b.id ∈ st.committed
  · rw [applyDedup_mem h]
    exact hst
  · rw [applyDedup_fresh h]
    exact ⟨Snapshot.apply_valid (happ h), List.nodup_cons.mpr ⟨h, hst.2⟩⟩

/-- When a batch ID is fresh (e.g., under exactly-once delivery), deduplicated and raw
application agree on the resulting snapshot. -/
theorem applyDedup_eq_applyRaw_of_fresh {st : Boundary} {b : Batch} (h : b.id ∉ st.committed) :
    (st.applyDedup b).snapshot = (st.applyRaw b).snapshot := by
  rw [applyDedup_fresh h]
  rfl

theorem applyDedupList_nil (st : Boundary) : st.applyDedupList [] = st := rfl

theorem applyDedupList_cons (st : Boundary) (b : Batch) (bs : List Batch) :
    st.applyDedupList (b :: bs) = (st.applyDedup b).applyDedupList bs := rfl

theorem applyDedupList_append (st : Boundary) (bs₁ bs₂ : List Batch) :
    st.applyDedupList (bs₁ ++ bs₂) = (st.applyDedupList bs₁).applyDedupList bs₂ :=
  List.foldl_append

theorem applyDedup_committed_subset {st : Boundary} {b : Batch} {id : Nat}
    (h : id ∈ st.committed) : id ∈ (st.applyDedup b).committed := by
  by_cases hb : b.id ∈ st.committed
  · rwa [applyDedup_mem hb]
  · rw [applyDedup_fresh hb]
    exact List.mem_cons_of_mem b.id h

theorem applyDedupList_committed_subset {st : Boundary} {bs : List Batch} {id : Nat}
    (h : id ∈ st.committed) : id ∈ (st.applyDedupList bs).committed := by
  induction bs generalizing st with
  | nil => exact h
  | cons b rest ih => exact ih (applyDedup_committed_subset h)

/-- Replaying a batch later in a stream after it has already been committed is a no-op. -/
theorem applyDedupList_replay_later (st : Boundary) (b : Batch) (between : List Batch) :
    ((st.applyDedup b).applyDedupList between).applyDedup b =
      (st.applyDedup b).applyDedupList between := by
  have hb : b.id ∈ (st.applyDedup b).committed := by
    by_cases h : b.id ∈ st.committed
    · rwa [applyDedup_mem h]
    · rw [applyDedup_fresh h]
      exact List.mem_cons_self ..
  exact applyDedup_mem (applyDedupList_committed_subset hb)

/-- Counterexample against unconditional exactly-once claims: replaying a non-zero batch via
`applyRaw` double-counts the inserted row. -/
theorem applyRaw_replay_not_idempotent :
    ∃ (st : Boundary) (b : Batch),
      ¬ ((st.applyRaw b).applyRaw b).snapshot.Equiv (st.applyRaw b).snapshot := by
  refine ⟨Boundary.empty, ⟨1, Delta.insert [1]⟩, ?_⟩
  intro h
  have hr := h [1]
  simp [Boundary.empty, applyRaw, Snapshot.weight_apply, Delta.weight_insert] at hr

end Boundary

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

/-! ## Multi-Table Database Snapshots and DAG Integration -/

/-- A multi-table signed delta keyed by relation name. -/
abbrev DBDelta := String → Delta

/-- A multi-table committed snapshot keyed by relation name. -/
abbrev DBSnapshot := String → Snapshot

namespace DBSnapshot

def ofDB (db : DB) : DBSnapshot :=
  fun name => Snapshot.ofTable (db name)

def toDB (s : DBSnapshot) : DB :=
  fun name => (s name).toTable

def apply (s : DBSnapshot) (d : DBDelta) : DBSnapshot :=
  fun name => (s name).apply (d name)

def Valid (s : DBSnapshot) : Prop :=
  ∀ name, (s name).Valid

def Applicable (d : DBDelta) (s : DBSnapshot) : Prop :=
  ∀ name, (d name).Applicable (s name)

theorem valid_ofDB (db : DB) : (ofDB db).Valid :=
  fun name => Snapshot.valid_ofTable (db name)

theorem apply_valid {s : DBSnapshot} {d : DBDelta} (hd : Applicable d s) :
    (apply s d).Valid :=
  fun name => Snapshot.apply_valid (hd name)

end DBSnapshot

/-- Incremental filter correctness directly against SummonDB's frozen `DAG.Node.exec`. -/
theorem exec_filter_incremental (db : DB) (get : Nat → Table) (i : Nat) (p : Pred)
    {s : Snapshot} {d : Delta}
    (hget : get i = (s.apply d).toTable) (hd : d.Applicable s) :
    ((s.filter p).apply (Delta.filterPred p d)).toTable.Perm
      (DAG.Node.exec db get (.filter p i)) := by
  simp only [DAG.Node.exec, hget]
  exact Snapshot.filter_incremental_perm p hd

/-- Incremental filter correctness directly against SummonDB's frozen `DAG.eval` on
`[.filter p 0, .scan name]`. -/
theorem eval_filter_scan_incremental (s : DBSnapshot) (d : DBDelta) (name : String) (p : Pred)
    (hd : (d name).Applicable (s name)) :
    (((s name).filter p).apply (Delta.filterPred p (d name))).toTable.Perm
      (DAG.eval (DBSnapshot.toDB (DBSnapshot.apply s d)) [.filter p 0, .scan name]) := by
  simp only [DAG.eval, DAG.tables, DAG.tabulate, DAG.read, DAG.Node.exec,
    DBSnapshot.toDB, DBSnapshot.apply]
  exact Snapshot.filter_incremental_perm p hd

/-- `FilterView.step` correctness directly against `DAG.eval` on `[.filter p 0, .scan name]`. -/
theorem FilterView.step_eval_scan_sound (s : DBSnapshot) (d : DBDelta) (name : String)
    (v : FilterView)
    (hd : (d name).Applicable (s name)) (hinv : v.Invariant (s name)) :
    (v.step (d name)).1.output.toTable.Perm
      (DAG.eval (DBSnapshot.toDB (DBSnapshot.apply s d)) [.filter v.pred 0, .scan name]) := by
  simp only [DAG.eval, DAG.tables, DAG.tabulate, DAG.read, DAG.Node.exec,
    DBSnapshot.toDB, DBSnapshot.apply]
  exact FilterView.step_sound hd hinv

/-- Two incremental filter views sharing the same source snapshot and delta stream both
preserve exact bag agreement with batch evaluation on the updated source snapshot. -/
theorem FilterView.shared_source_sound {s : Snapshot} {v₁ v₂ : FilterView} {d : Delta}
    (hd : d.Applicable s) (h₁ : v₁.Invariant s) (h₂ : v₂.Invariant s) :
    (v₁.step d).1.output.toTable.Perm ((s.apply d).toTable.filter (test v₁.pred)) ∧
    (v₂.step d).1.output.toTable.Perm ((s.apply d).toTable.filter (test v₂.pred)) :=
  ⟨FilterView.step_sound hd h₁, FilterView.step_sound hd h₂⟩

end SummonDB.Stream
