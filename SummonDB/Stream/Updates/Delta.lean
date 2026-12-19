import Mathlib.Data.List.Perm.Basic
import SummonDB.DAG.Evaluation
import SummonDB.Semantics.Predicates

namespace SummonDB.Stream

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

end SummonDB.Stream
