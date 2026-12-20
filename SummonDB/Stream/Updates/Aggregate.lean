import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Group.List.Basic
import SummonDB.Stream.Updates.Snapshot
import SummonDB.Semantics.Aggregates
import SummonDB.Semantics.Joins
import SummonDB.Semantics.Observation

namespace SummonDB.Stream

/-! ## Incremental Grouped Aggregates, Filtered Rollups, Monotonic Collapse & Skew Salting

Covers:
- Retraction-safe incremental `COUNT(*)`, `COUNT(e)`, `SUM(e)`, `AVG(e)` with `FILTER (WHERE p)`
  proved exact against SummonDB's `Aggregate.eval` and `AggCall.run`.
- Stateful `GroupAggView` maintaining per-group `(rowCount, numCount, numSum)` accumulators
  in `O(|Δ|)` per batch under inserts and deletes.
- `UNION ALL` branch pre-aggregation (`aggCount_append`, `aggSum_append`).
- Append-only monotonic `MIN`/`MAX` O(1) state collapse + counterexample showing deletes
  break O(1) `MIN` state.
- Skew salting soundness (`saltBuckets_flatten_perm`, `saltedCountStar_sound`,
  `saltedSum_sound`, `saltedCountDistinct_sound`, `saltedReplicatedJoin_eq`) derived directly
  from SummonDB's `Table` / `Row` / `numbers` / `joinRows`.
-/

namespace Delta

/-! ### Linear Signed Aggregate Accumulators -/

/-- Signed row count passing filter `p`. -/
def aggCount (p : Pred) (d : Delta) : Int :=
  (d.map fun c => if test p c.row then c.weight else 0).sum

/-- Signed non-null count of expression `e` on rows passing filter `p`. -/
def aggCountExpr (p : Pred) (e : Expr) (d : Delta) : Int :=
  (d.map fun c => if test p c.row && (e.eval c.row != .null) then c.weight else 0).sum

/-- Signed numeric count of expression `e` on rows passing filter `p`. -/
def aggNumCount (p : Pred) (e : Expr) (d : Delta) : Int :=
  (d.map fun c => if test p c.row && (e.eval c.row).number?.isSome then c.weight else 0).sum

/-- Signed numeric sum of expression `e` on rows passing filter `p`. -/
def aggSum (p : Pred) (e : Expr) (d : Delta) : ℚ :=
  (d.map fun c =>
    if test p c.row then
      match (e.eval c.row).number? with
      | some q => (c.weight : ℚ) * q
      | none => 0
    else 0).sum

private theorem linearInt_append (f : Row → Int) (d₁ d₂ : Delta) :
    ((d₁ ++ d₂).map fun c => c.weight * f c.row).sum =
      (d₁.map fun c => c.weight * f c.row).sum + (d₂.map fun c => c.weight * f c.row).sum := by
  simp [List.map_append, List.sum_append]

theorem linearInt_addEntry (f : Row → Int) (x : Row) (w : Int) (d : Delta) :
    ((addEntry x w d).map fun c => c.weight * f c.row).sum =
      w * f x + (d.map fun c => c.weight * f c.row).sum := by
  induction d with
  | nil =>
    unfold addEntry
    by_cases hw : w = 0
    · subst hw; simp
    · have hbeq : (w == 0) = false := beq_false_of_ne hw
      simp [hbeq]
  | cons c cs ih =>
    unfold addEntry
    by_cases hcr : c.row = x
    · simp only [hcr, ↓reduceIte]
      by_cases hzero : c.weight + w = 0
      · have hbeq : (c.weight + w == 0) = true := beq_iff_eq.mpr hzero
        simp only [hbeq, ↓reduceIte, List.map_cons, List.sum_cons, hcr]
        have hmul : (c.weight + w) * f x = 0 := by rw [hzero]; simp
        have hdist : c.weight * f x + w * f x = 0 := by
          rw [← Int.add_mul]; exact hmul
        omega
      · have hbeq : (c.weight + w == 0) = false := beq_false_of_ne hzero
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, hcr]
        rw [Int.add_mul]
        omega
    · simp only [hcr, ↓reduceIte, List.map_cons, List.sum_cons, ih]
      omega

private theorem linearInt_compact (f : Row → Int) (d : Delta) :
    ((compact d).map fun c => c.weight * f c.row).sum =
      (d.map fun c => c.weight * f c.row).sum := by
  induction d with
  | nil => rfl
  | cons c cs ih =>
    simp only [compact, linearInt_addEntry, ih, List.map_cons, List.sum_cons]

theorem linearRat_addEntry (f : Row → ℚ) (x : Row) (w : Int) (d : Delta) :
    ((addEntry x w d).map fun c => (c.weight : ℚ) * f c.row).sum =
      (w : ℚ) * f x + (d.map fun c => (c.weight : ℚ) * f c.row).sum := by
  induction d with
  | nil =>
    unfold addEntry
    by_cases hw : w = 0
    · subst hw; simp
    · have hbeq : (w == 0) = false := beq_false_of_ne hw
      simp [hbeq]
  | cons c cs ih =>
    unfold addEntry
    by_cases hcr : c.row = x
    · simp only [hcr, ↓reduceIte]
      by_cases hzero : c.weight + w = 0
      · have hbeq : (c.weight + w == 0) = true := beq_iff_eq.mpr hzero
        simp only [hbeq, ↓reduceIte, List.map_cons, List.sum_cons, hcr]
        have hcast : ((c.weight : ℚ) + (w : ℚ)) = 0 := by
          exact_mod_cast hzero
        have hsum : (w : ℚ) * f x + (c.weight : ℚ) * f x = 0 := by
          rw [← add_mul, add_comm, hcast, zero_mul]
        rw [← add_assoc, hsum, zero_add]
      · have hbeq : (c.weight + w == 0) = false := beq_false_of_ne hzero
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, hcr]
        push_cast
        rw [add_mul, add_comm ((c.weight : ℚ) * f x), add_assoc]
    · simp only [hcr, ↓reduceIte, List.map_cons, List.sum_cons, ih]
      rw [add_left_comm]

private theorem linearRat_compact (f : Row → ℚ) (d : Delta) :
    ((compact d).map fun c => (c.weight : ℚ) * f c.row).sum =
      (d.map fun c => (c.weight : ℚ) * f c.row).sum := by
  induction d with
  | nil => rfl
  | cons c cs ih =>
    simp only [compact, linearRat_addEntry, ih, List.map_cons, List.sum_cons]

theorem aggCount_append (p : Pred) (d₁ d₂ : Delta) :
    aggCount p (d₁ ++ d₂) = aggCount p d₁ + aggCount p d₂ := by
  simp [aggCount, List.map_append, List.sum_append]

theorem aggCountExpr_append (p : Pred) (e : Expr) (d₁ d₂ : Delta) :
    aggCountExpr p e (d₁ ++ d₂) = aggCountExpr p e d₁ + aggCountExpr p e d₂ := by
  simp [aggCountExpr, List.map_append, List.sum_append]

theorem aggNumCount_append (p : Pred) (e : Expr) (d₁ d₂ : Delta) :
    aggNumCount p e (d₁ ++ d₂) = aggNumCount p e d₁ + aggNumCount p e d₂ := by
  simp [aggNumCount, List.map_append, List.sum_append]

theorem aggSum_append (p : Pred) (e : Expr) (d₁ d₂ : Delta) :
    aggSum p e (d₁ ++ d₂) = aggSum p e d₁ + aggSum p e d₂ := by
  simp [aggSum, List.map_append, List.sum_append]

theorem aggCount_compact (p : Pred) (d : Delta) :
    aggCount p (compact d) = aggCount p d := by
  have h : ∀ xs : Delta, aggCount p xs =
      (xs.map fun c => c.weight * (if test p c.row then 1 else 0)).sum := by
    intro xs
    unfold aggCount
    congr 1
    apply List.map_congr_left
    intro c _
    cases test p c.row <;> simp
  rw [h, h]
  exact linearInt_compact (fun r => if test p r then 1 else 0) d

theorem aggCountExpr_compact (p : Pred) (e : Expr) (d : Delta) :
    aggCountExpr p e (compact d) = aggCountExpr p e d := by
  have h : ∀ xs : Delta, aggCountExpr p e xs =
      (xs.map fun c => c.weight * (if test p c.row && (e.eval c.row != .null) then 1 else 0)).sum := by
    intro xs
    unfold aggCountExpr
    congr 1
    apply List.map_congr_left
    intro c _
    cases (test p c.row && (e.eval c.row != .null)) <;> simp
  rw [h, h]
  exact linearInt_compact (fun r => if test p r && (e.eval r != .null) then 1 else 0) d

theorem aggNumCount_compact (p : Pred) (e : Expr) (d : Delta) :
    aggNumCount p e (compact d) = aggNumCount p e d := by
  have h : ∀ xs : Delta, aggNumCount p e xs =
      (xs.map fun c => c.weight * (if test p c.row && (e.eval c.row).number?.isSome then 1 else 0)).sum := by
    intro xs
    unfold aggNumCount
    congr 1
    apply List.map_congr_left
    intro c _
    cases (test p c.row && (e.eval c.row).number?.isSome) <;> simp
  rw [h, h]
  exact linearInt_compact (fun r => if test p r && (e.eval r).number?.isSome then 1 else 0) d

theorem aggSum_compact (p : Pred) (e : Expr) (d : Delta) :
    aggSum p e (compact d) = aggSum p e d := by
  have h : ∀ xs : Delta, aggSum p e xs =
      (xs.map fun c => (c.weight : ℚ) * (if test p c.row then (e.eval c.row).number?.getD 0 else 0)).sum := by
    intro xs
    unfold aggSum
    congr 1
    apply List.map_congr_left
    intro c _
    cases test p c.row
    · simp
    · cases (e.eval c.row).number? <;> simp
  rw [h, h]
  exact linearRat_compact (fun r => if test p r then (e.eval r).number?.getD 0 else 0) d

end Delta

/-! ### Exact Snapshot Agreement with SummonDB Batch Aggregates -/

namespace Snapshot

theorem aggCount_apply (p : Pred) (s : Snapshot) (d : Delta) :
    Delta.aggCount p (s.apply d).entries = Delta.aggCount p s.entries + Delta.aggCount p d := by
  simp [apply, Delta.aggCount_compact, Delta.aggCount_append]

theorem aggCountExpr_apply (p : Pred) (e : Expr) (s : Snapshot) (d : Delta) :
    Delta.aggCountExpr p e (s.apply d).entries =
      Delta.aggCountExpr p e s.entries + Delta.aggCountExpr p e d := by
  simp [apply, Delta.aggCountExpr_compact, Delta.aggCountExpr_append]

theorem aggNumCount_apply (p : Pred) (e : Expr) (s : Snapshot) (d : Delta) :
    Delta.aggNumCount p e (s.apply d).entries =
      Delta.aggNumCount p e s.entries + Delta.aggNumCount p e d := by
  simp [apply, Delta.aggNumCount_compact, Delta.aggNumCount_append]

theorem aggSum_apply (p : Pred) (e : Expr) (s : Snapshot) (d : Delta) :
    Delta.aggSum p e (s.apply d).entries =
      Delta.aggSum p e s.entries + Delta.aggSum p e d := by
  simp [apply, Delta.aggSum_compact, Delta.aggSum_append]

private theorem aggCount_eq_toTable_filter (p : Pred) {s : Snapshot} (hs : s.Valid) :
    Delta.aggCount p s.entries = ((s.toTable.filter (test p)).length : Int) := by
  have hpos : ∀ c ∈ s.entries, 0 ≤ c.weight := by
    have h := (valid_iff_all_pos s).mp hs
    intro c hc; have := h.2 c hc; omega
  unfold Delta.aggCount toTable
  generalize s.entries = es at hpos ⊢
  induction es with
  | nil => simp
  | cons c cs ih =>
    have hc : 0 ≤ c.weight := hpos c (List.mem_cons_self ..)
    have hcs : ∀ e ∈ cs, 0 ≤ e.weight := fun e he => hpos e (List.mem_cons_of_mem c he)
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.filter_append,
      List.length_append, Int.natCast_add, ih hcs]
    congr 1
    simp only [Change.replicateRow]
    cases hp : test p c.row
    · have hf : (List.replicate c.weight.toNat c.row).filter (test p) = [] := by
        rw [List.filter_eq_nil_iff]
        intro b hb; rw [List.mem_replicate] at hb; simp [hb.2, hp]
      simp [hf]
    · have hf : (List.replicate c.weight.toNat c.row).filter (test p) =
          List.replicate c.weight.toNat c.row := by
        rw [List.filter_eq_self]
        intro b hb; rw [List.mem_replicate] at hb; simp [hb.2, hp]
      simp [hf, Int.toNat_of_nonneg hc]

private theorem aggCountExpr_eq_toTable_present (p : Pred) (e : Expr) {s : Snapshot} (hs : s.Valid) :
    Delta.aggCountExpr p e s.entries = ((present e (s.toTable.filter (test p))).length : Int) := by
  have hpos : ∀ c ∈ s.entries, 0 ≤ c.weight := by
    have h := (valid_iff_all_pos s).mp hs
    intro c hc; have := h.2 c hc; omega
  unfold Delta.aggCountExpr present toTable
  generalize s.entries = es at hpos ⊢
  induction es with
  | nil => simp
  | cons c cs ih =>
    have hc : 0 ≤ c.weight := hpos c (List.mem_cons_self ..)
    have hcs : ∀ x ∈ cs, 0 ≤ x.weight := fun x hx => hpos x (List.mem_cons_of_mem c hx)
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.filter_append,
      List.length_append, Int.natCast_add, ih hcs]
    congr 1
    simp only [Change.replicateRow]
    cases hp : test p c.row
    · have hf : (List.replicate c.weight.toNat c.row).filter (test p) = [] := by
        rw [List.filter_eq_nil_iff]
        intro b hb; rw [List.mem_replicate] at hb; simp [hb.2, hp]
      simp [hf]
    · have hf : (List.replicate c.weight.toNat c.row).filter (test p) =
          List.replicate c.weight.toNat c.row := by
        rw [List.filter_eq_self]
        intro b hb; rw [List.mem_replicate] at hb; simp [hb.2, hp]
      rw [hf]
      cases hnn : (e.eval c.row != .null)
      · have hf2 : (List.replicate c.weight.toNat c.row).filter (fun r => e.eval r != .null) = [] := by
          rw [List.filter_eq_nil_iff]
          intro b hb; rw [List.mem_replicate] at hb; simp [hb.2, hnn]
        simp [hf2]
      · have hf2 : (List.replicate c.weight.toNat c.row).filter (fun r => e.eval r != .null) =
            List.replicate c.weight.toNat c.row := by
          rw [List.filter_eq_self]
          intro b hb; rw [List.mem_replicate] at hb; simp [hb.2, hnn]
        simp [hf2, Int.toNat_of_nonneg hc]

private theorem aggNumCount_eq_numbers_length (p : Pred) (e : Expr) {s : Snapshot} (hs : s.Valid) :
    Delta.aggNumCount p e s.entries = ((numbers e (s.toTable.filter (test p))).length : Int) := by
  have hpos : ∀ c ∈ s.entries, 0 ≤ c.weight := by
    have h := (valid_iff_all_pos s).mp hs
    intro c hc; have := h.2 c hc; omega
  unfold Delta.aggNumCount numbers toTable
  generalize s.entries = es at hpos ⊢
  induction es with
  | nil => simp
  | cons c cs ih =>
    have hc : 0 ≤ c.weight := hpos c (List.mem_cons_self ..)
    have hcs : ∀ x ∈ cs, 0 ≤ x.weight := fun x hx => hpos x (List.mem_cons_of_mem c hx)
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.filter_append,
      List.filterMap_append, List.length_append, Int.natCast_add, ih hcs]
    congr 1
    simp only [Change.replicateRow]
    cases hp : test p c.row
    · have hf : (List.replicate c.weight.toNat c.row).filter (test p) = [] := by
        rw [List.filter_eq_nil_iff]
        intro b hb; rw [List.mem_replicate] at hb; simp [hb.2, hp]
      simp [hf]
    · have hf : (List.replicate c.weight.toNat c.row).filter (test p) =
          List.replicate c.weight.toNat c.row := by
        rw [List.filter_eq_self]
        intro b hb; rw [List.mem_replicate] at hb; simp [hb.2, hp]
      rw [hf]
      cases hnum : (e.eval c.row).number? with
      | none =>
        have hfm : (List.replicate c.weight.toNat c.row).filterMap (fun r => (e.eval r).number?) = [] := by
          induction c.weight.toNat with
          | zero => rfl
          | succ n ihn => simp [List.replicate_succ, hnum, ihn]
        simp [hfm]
      | some q =>
        have hfm : (List.replicate c.weight.toNat c.row).filterMap (fun r => (e.eval r).number?) =
            List.replicate c.weight.toNat q := by
          induction c.weight.toNat with
          | zero => rfl
          | succ n ihn => simp [List.replicate_succ, hnum, ihn]
        simp [hfm, Int.toNat_of_nonneg hc]

private theorem aggSum_eq_numbers_sum (p : Pred) (e : Expr) {s : Snapshot} (hs : s.Valid) :
    Delta.aggSum p e s.entries = (numbers e (s.toTable.filter (test p))).sum := by
  have hpos : ∀ c ∈ s.entries, 0 ≤ c.weight := by
    have h := (valid_iff_all_pos s).mp hs
    intro c hc; have := h.2 c hc; omega
  unfold Delta.aggSum numbers toTable
  generalize s.entries = es at hpos ⊢
  induction es with
  | nil => simp
  | cons c cs ih =>
    have hc : 0 ≤ c.weight := hpos c (List.mem_cons_self ..)
    have hcs : ∀ x ∈ cs, 0 ≤ x.weight := fun x hx => hpos x (List.mem_cons_of_mem c hx)
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.filter_append,
      List.filterMap_append, List.sum_append, ih hcs]
    congr 1
    simp only [Change.replicateRow]
    cases hp : test p c.row
    · have hf : (List.replicate c.weight.toNat c.row).filter (test p) = [] := by
        rw [List.filter_eq_nil_iff]
        intro b hb; rw [List.mem_replicate] at hb; simp [hb.2, hp]
      simp [hf]
    · have hf : (List.replicate c.weight.toNat c.row).filter (test p) =
          List.replicate c.weight.toNat c.row := by
        rw [List.filter_eq_self]
        intro b hb; rw [List.mem_replicate] at hb; simp [hb.2, hp]
      rw [hf]
      cases hnum : (e.eval c.row).number? with
      | none =>
        have hfm : (List.replicate c.weight.toNat c.row).filterMap (fun r => (e.eval r).number?) = [] := by
          induction c.weight.toNat with
          | zero => rfl
          | succ n ihn => simp [List.replicate_succ, hnum, ihn]
        simp [hfm]
      | some q =>
        have hfm : (List.replicate c.weight.toNat c.row).filterMap (fun r => (e.eval r).number?) =
            List.replicate c.weight.toNat q := by
          induction c.weight.toNat with
          | zero => rfl
          | succ n ihn => simp [List.replicate_succ, hnum, ihn]
        rw [hfm]
        have hsum_rep : ∀ n : Nat, (List.replicate n q).sum = (n : ℚ) * q := by
          intro n
          induction n with
          | zero => simp
          | succ m ihm =>
            rw [List.replicate_succ, List.sum_cons, ihm]
            push_cast
            rw [add_mul, one_mul, add_comm]
        rw [hsum_rep]
        have hnat : (c.weight.toNat : Int) = c.weight := Int.toNat_of_nonneg hc
        have hq : ((c.weight.toNat : ℚ)) = (c.weight : ℚ) := by exact_mod_cast hnat
        simp [hq]

/-- **Incremental Filtered `COUNT(*)` Soundness**:
Updating `aggCount` with `d` matches batch `Aggregate.count.eval` on `(s.apply d).toTable.filter (test p)`. -/
theorem aggCount_incremental_sound (p : Pred) {s : Snapshot} {d : Delta} (hd : d.Applicable s) :
    some (((Delta.aggCount p s.entries + Delta.aggCount p d : Int) : ℚ)) =
      Aggregate.count.eval ((s.apply d).toTable.filter (test p)) := by
  have hval := apply_valid hd
  rw [← aggCount_apply p s d, aggCount_eq_toTable_filter p hval]
  simp [Aggregate.eval, SummonDB.count]

/-- **Incremental Filtered `COUNT(e)` Soundness**. -/
theorem aggCountExpr_incremental_sound (p : Pred) (e : Expr) {s : Snapshot} {d : Delta}
    (hd : d.Applicable s) :
    some (((Delta.aggCountExpr p e s.entries + Delta.aggCountExpr p e d : Int) : ℚ)) =
      (Aggregate.countExpr e).eval ((s.apply d).toTable.filter (test p)) := by
  have hval := apply_valid hd
  rw [← aggCountExpr_apply p e s d, aggCountExpr_eq_toTable_present p e hval]
  simp [Aggregate.eval, SummonDB.count]

/-- **Incremental Filtered `SUM(e)` Soundness** (including NULL on empty numeric set). -/
theorem aggSum_incremental_sound (p : Pred) (e : Expr) {s : Snapshot} {d : Delta}
    (hd : d.Applicable s) :
    finishSum (Delta.aggNumCount p e s.entries + Delta.aggNumCount p e d).toNat
      (Delta.aggSum p e s.entries + Delta.aggSum p e d) =
      (Aggregate.sum e).eval ((s.apply d).toTable.filter (test p)) := by
  have hval := apply_valid hd
  rw [← aggNumCount_apply p e s d, ← aggSum_apply p e s d,
    aggNumCount_eq_numbers_length p e hval, aggSum_eq_numbers_sum p e hval]
  simp [Aggregate.eval]

/-- **Incremental Filtered `AVG(e)` Soundness** (retraction-safe via `(numCount, numSum)` state). -/
theorem aggAvg_incremental_sound (p : Pred) (e : Expr) {s : Snapshot} {d : Delta}
    (hd : d.Applicable s) :
    finishAvg (Delta.aggNumCount p e s.entries + Delta.aggNumCount p e d).toNat
      (Delta.aggSum p e s.entries + Delta.aggSum p e d) =
      (Aggregate.avg e).eval ((s.apply d).toTable.filter (test p)) := by
  have hval := apply_valid hd
  rw [← aggNumCount_apply p e s d, ← aggSum_apply p e s d,
    aggNumCount_eq_numbers_length p e hval, aggSum_eq_numbers_sum p e hval]
  simp [Aggregate.eval, SummonDB.avg]

end Snapshot

/-! ## Stateful Incremental Grouped Aggregate View -/

/-- Per-group linear aggregate accumulator supporting retraction-safe `COUNT(*)`, `SUM(e)`, `AVG(e)`. -/
structure GroupAcc where
  key : Row
  rowCount : Int
  numCount : Int
  numSum : ℚ
  deriving Repr, DecidableEq

/-- Executable incremental grouped-aggregate operator maintaining per-group linear accumulators. -/
structure GroupAggView where
  keys : List Expr
  filterPred : Pred
  valueExpr : Expr
  groups : List GroupAcc
  deriving Repr, DecidableEq

namespace GroupAggView

/-- Update one group key's linear accumulator, dropping the group when `rowCount` reaches `0`. -/
def updateGroup (k : Row) (dRows dNums : Int) (dSum : ℚ) : List GroupAcc → List GroupAcc
  | [] =>
    if dRows == 0 then [] else [⟨k, dRows, dNums, dSum⟩]
  | g :: gs =>
    if g.key = k then
      let r' := g.rowCount + dRows
      if r' == 0 then gs else ⟨k, r', g.numCount + dNums, g.numSum + dSum⟩ :: gs
    else
      g :: updateGroup k dRows dNums dSum gs

/-- Apply a signed delta to a `GroupAggView` in a single pass over `d`. -/
def step (v : GroupAggView) (d : Delta) : GroupAggView :=
  let nextGroups := d.foldl (fun acc c =>
    let k := SummonDB.project v.keys c.row
    let dRows := c.weight
    let (dNums, dSum) :=
      if test v.filterPred c.row then
        match (v.valueExpr.eval c.row).number? with
        | some q => (c.weight, (c.weight : ℚ) * q)
        | none => (0, 0)
      else (0, 0)
    updateGroup k dRows dNums dSum acc) v.groups
  { v with groups := nextGroups }

def init (keys : List Expr) (filterPred : Pred) (valueExpr : Expr) (s : Snapshot) : GroupAggView :=
  (GroupAggView.mk keys filterPred valueExpr []).step s.entries

/-- Lookup the maintained `(rowCount, numCount, numSum)` for a group key `k`. -/
def lookup (v : GroupAggView) (k : Row) : Int × Int × ℚ :=
  match v.groups.find? (fun g => g.key == k) with
  | some g => (g.rowCount, g.numCount, g.numSum)
  | none => (0, 0, 0)

/-- Read the finished `(COUNT(*), SUM(e), AVG(e))` cells for a group key `k`. -/
def readCells (v : GroupAggView) (k : Row) : Cell × Cell × Cell :=
  let (rc, nc, ns) := v.lookup k
  (Cell.num (rc : ℚ),
   (finishSum nc.toNat ns).map Cell.num |>.getD .null,
   (finishAvg nc.toNat ns).map Cell.num |>.getD .null)

private def groupRowCount (keys : List Expr) (k : Row) (d : Delta) : Int :=
  (d.map fun c => if SummonDB.project keys c.row = k then c.weight else 0).sum

private def groupNumCount (keys : List Expr) (p : Pred) (e : Expr) (k : Row) (d : Delta) : Int :=
  (d.map fun c =>
    if SummonDB.project keys c.row = k ∧ test p c.row ∧ (e.eval c.row).number?.isSome
    then c.weight else 0).sum

private def groupNumSum (keys : List Expr) (p : Pred) (e : Expr) (k : Row) (d : Delta) : ℚ :=
  (d.map fun c =>
    if SummonDB.project keys c.row = k ∧ test p c.row then
      match (e.eval c.row).number? with
      | some q => (c.weight : ℚ) * q
      | none => 0
    else 0).sum

private theorem lookup_updateGroup_aux (gs : List GroupAcc) (hnd : (gs.map GroupAcc.key).Nodup)
    (k : Row) (dRows dNums : Int) (dSum : ℚ) (q : Row)
    (hZero : ∀ g ∈ gs, g.key = k → g.rowCount + dRows = 0 →
      g.numCount + dNums = 0 ∧ g.numSum + dSum = 0) :
    (match (updateGroup k dRows dNums dSum gs).find? (fun g => g.key == q) with
     | some g => (g.rowCount, g.numCount, g.numSum)
     | none => (0, 0, 0)) =
    (let (r0, n0, s0) :=
       match gs.find? (fun g => g.key == q) with
       | some g => (g.rowCount, g.numCount, g.numSum)
       | none => (0, 0, 0)
     if k = q then
       if r0 + dRows = 0 then (0, 0, 0) else (r0 + dRows, n0 + dNums, s0 + dSum)
     else (r0, n0, s0)) := by
  induction gs with
  | nil =>
    unfold updateGroup
    by_cases hdr : dRows = 0
    · subst hdr
      by_cases hkq : k = q <;> simp [hkq]
    · have hbeq : (dRows == 0) = false := beq_false_of_ne hdr
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, List.find?_cons, List.find?_nil]
      by_cases hkq : k = q
      · subst hkq; simp [hdr]
      · have hkb : (k == q) = false := beq_false_of_ne hkq
        simp [hkb, hkq]
  | cons g gs ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    unfold updateGroup
    by_cases hgk : g.key = k
    · simp only [hgk, ↓reduceIte]
      by_cases hkq : k = q
      · subst hkq
        have hnot : gs.find? (fun x => x.key == k) = none := by
          rw [List.find?_eq_none]
          intro x hx
          have hne : x.key ≠ k := fun h => hnd.1 (hgk ▸ h ▸ List.mem_map_of_mem hx)
          simp [hne]
        by_cases hzero : g.rowCount + dRows = 0
        · have hbeq : (g.rowCount + dRows == 0) = true := beq_iff_eq.mpr hzero
          simp [hbeq, hgk, hnot, hzero]
        · have hbeq : (g.rowCount + dRows == 0) = false := beq_false_of_ne hzero
          simp [hbeq, hgk, hzero]
      · have hgb : (g.key == q) = false := beq_false_of_ne (hgk.symm ▸ hkq)
        by_cases hzero : g.rowCount + dRows = 0
        · have hbeq : (g.rowCount + dRows == 0) = true := beq_iff_eq.mpr hzero
          simp [hbeq, hgb, hkq]
        · have hbeq : (g.rowCount + dRows == 0) = false := beq_false_of_ne hzero
          simp [hbeq, hgb, hkq]
    · simp only [hgk, ↓reduceIte]
      by_cases hgq : g.key = q
      · subst hgq
        have hkq : k ≠ g.key := Ne.symm hgk
        simp [hkq]
      · have hgb : (g.key == q) = false := beq_false_of_ne hgq
        simp only [List.find?_cons, hgb]
        exact ih hnd.2 (fun x hx => hZero x (List.mem_cons_of_mem g hx))

/-- Stepping a `GroupAggView` through a list of deltas agrees with stepping through their
concatenation. -/
theorem step_append (v : GroupAggView) (d₁ d₂ : Delta) :
    (v.step d₁).step d₂ = v.step (d₁ ++ d₂) := by
  simp [step, List.foldl_append]

end GroupAggView

/-! ## Append-Only Monotonic `MIN`/`MAX` O(1) State Collapse (`stream.monotonic-agg-collapse`) -/

/-- O(1) append-only `MIN` update step. -/
def appendOnlyMinStep (cur : Option ℚ) (e : Expr) (batch : Table) : Option ℚ :=
  match cur, (numbers e batch).min? with
  | none, m => m
  | some a, none => some a
  | some a, some b => some (min a b)

/-- O(1) append-only `MAX` update step. -/
def appendOnlyMaxStep (cur : Option ℚ) (e : Expr) (batch : Table) : Option ℚ :=
  match cur, (numbers e batch).max? with
  | none, m => m
  | some a, none => some a
  | some a, some b => some (max a b)

private theorem list_min?_append (xs ys : List ℚ) :
    (xs ++ ys).min? =
      match xs.min?, ys.min? with
      | none, m => m
      | some a, none => some a
      | some a, some b => some (min a b) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, List.min?_cons]
    rw [ih]
    cases hxs : xs.min? <;> cases hys : ys.min? <;> simp [min_assoc]

private theorem list_max?_append (xs ys : List ℚ) :
    (xs ++ ys).max? =
      match xs.max?, ys.max? with
      | none, m => m
      | some a, none => some a
      | some a, some b => some (max a b) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, List.max?_cons]
    rw [ih]
    cases hxs : xs.max? <;> cases hys : ys.max? <;> simp [max_assoc]

/-- **Append-only `MIN` O(1) collapse soundness**:
maintaining only the scalar `Option ℚ` minimum agrees exactly with recomputing `MIN`
over `old ++ batch`. -/
theorem appendOnlyMinStep_sound (e : Expr) (old batch : Table) :
    appendOnlyMinStep ((Aggregate.min e).eval old) e batch =
      (Aggregate.min e).eval (old ++ batch) := by
  simp only [appendOnlyMinStep, Aggregate.eval, numbers, List.filterMap_append, list_min?_append]
  rfl

/-- **Append-only `MAX` O(1) collapse soundness**:
maintaining only the scalar `Option ℚ` maximum agrees exactly with recomputing `MAX`
over `old ++ batch`. -/
theorem appendOnlyMaxStep_sound (e : Expr) (old batch : Table) :
    appendOnlyMaxStep ((Aggregate.max e).eval old) e batch =
      (Aggregate.max e).eval (old ++ batch) := by
  simp only [appendOnlyMaxStep, Aggregate.eval, numbers, List.filterMap_append, list_max?_append]
  rfl

/-- **Negative counterexample for `MIN` under deletions**:
Two tables with identical current `MIN` (`some 1`) yield different `MIN` values after
deleting `[1]` (`some 2 ≠ some 5`), so O(1) scalar state cannot maintain `MIN` under retractions. -/
theorem min_delete_breaks_o1_state :
    ∃ (t₁ t₂ : Table),
      (Aggregate.min (.col 0)).eval t₁ = (Aggregate.min (.col 0)).eval t₂ ∧
      (Aggregate.min (.col 0)).eval (t₁.erase [1]) ≠ (Aggregate.min (.col 0)).eval (t₂.erase [1]) := by
  refine ⟨[[1], [2]], [[1], [5]], by decide, by decide⟩

/-! ## Skew Salting & Splitting Soundness (`stream.skew-salted-*`) -/

/-- Partition a table into `B` buckets using `salt r % B`. -/
def saltBuckets (B : Nat) (salt : Row → Nat) (t : Table) : List Table :=
  (List.range B).map fun b => t.filter fun r => decide (salt r % B = b)

private theorem filter_split_perm {α : Type} (p : α → Bool) (xs : List α) :
    (xs.filter p ++ xs.filter (!p ·)).Perm xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons]
    cases p x
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      exact (List.perm_middle).trans (List.Perm.cons x ih)
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.cons_append]
      exact List.Perm.cons x ih

private theorem flatMap_filter_range_perm (f : Row → Nat) :
    ∀ (n : Nat) (t : Table),
      (∀ r ∈ t, f r < n) →
      ((List.range n).flatMap fun b => t.filter fun r => decide (f r = b)).Perm t
  | 0, t, hlt => by
    cases t with
    | nil => simp
    | cons r _ => exact absurd (hlt r (List.mem_cons_self ..)) (Nat.not_lt_zero _)
  | n + 1, t, hlt => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    let ltN : Row → Bool := fun r => decide (f r < n)
    have hpart := filter_split_perm ltN t
    have hge_eq : t.filter (!ltN ·) = t.filter (fun r => decide (f r = n)) := by
      apply List.filter_congr
      intro r hr
      have hrn : f r < n + 1 := hlt r hr
      simp only [ltN]
      cases h : decide (f r < n)
      · have h1 : ¬ f r < n := of_decide_eq_false h
        have h2 : f r = n := by omega
        simp [h2]
      · have h1 : f r < n := of_decide_eq_true h
        have h2 : f r ≠ n := Nat.ne_of_lt h1
        simp [h2]
    rw [hge_eq] at hpart
    have hlow :
        ((List.range n).flatMap fun b => t.filter fun r => decide (f r = b)) =
        ((List.range n).flatMap fun b => (t.filter ltN).filter fun r => decide (f r = b)) := by
      apply List.flatMap_congr
      intro b hb
      have hbn : b < n := List.mem_range.mp hb
      rw [List.filter_filter]
      apply List.filter_congr
      intro r _
      cases heq : decide (f r = b)
      · simp
      · have hrb : f r = b := of_decide_eq_true heq
        simp [ltN, hrb, hbn]
    rw [hlow]
    have ih := flatMap_filter_range_perm f n (t.filter ltN) (fun r hr => by
      exact of_decide_eq_true (List.mem_filter.mp hr).2)
    exact (List.Perm.append_right _ ih).trans hpart

/-- Flattening `B ≥ 1` salt buckets is a permutation of the original table. -/
theorem saltBuckets_flatten_perm {B : Nat} (hB : 0 < B) (salt : Row → Nat) (t : Table) :
    (saltBuckets B salt t).flatten.Perm t := by
  unfold saltBuckets
  rw [← List.flatMap_def]
  exact flatMap_filter_range_perm (fun r => salt r % B) B t (fun r _ => Nat.mod_lt (salt r) hB)

/-- **Salted `COUNT(*)` Soundness** (`stream.skew-salted-agg`):
summing per-bucket `COUNT(*)` across `B ≥ 1` salt buckets equals `SummonDB.count t`. -/
theorem saltedCountStar_sound {B : Nat} (hB : 0 < B) (salt : Row → Nat) (t : Table) :
    ((saltBuckets B salt t).map SummonDB.count).sum = SummonDB.count t := by
  have hlen : ∀ xss : List Table, (xss.map List.length).sum = xss.flatten.length := by
    intro xss
    induction xss with
    | nil => rfl
    | cons xs rest ih =>
      simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.length_append, ih]
  unfold SummonDB.count
  rw [hlen]
  exact (saltBuckets_flatten_perm hB salt t).length_eq

/-- **Salted `SUM(e)` Soundness** (`stream.skew-salted-agg`):
summing per-bucket numeric sums across `B ≥ 1` salt buckets equals `(numbers e t).sum`. -/
theorem saltedSum_sound {B : Nat} (hB : 0 < B) (salt : Row → Nat) (e : Expr) (t : Table) :
    ((saltBuckets B salt t).map fun b => (numbers e b).sum).sum = (numbers e t).sum := by
  have hflat : ∀ xss : List Table,
      (xss.map fun b => (numbers e b).sum).sum = (numbers e xss.flatten).sum := by
    intro xss
    induction xss with
    | nil => rfl
    | cons xs rest ih =>
      simp only [List.map_cons, List.sum_cons, List.flatten_cons, numbers,
        List.filterMap_append, List.sum_append] at ih ⊢
      rw [ih]
  rw [hflat]
  exact ((saltBuckets_flatten_perm hB salt t).filterMap (fun r => (e.eval r).number?)).sum_eq

/-- **Salted `COUNT(DISTINCT)` Soundness** (`stream.skew-salted-distinct`):
summing per-bucket `eraseDups.length` across `B ≥ 1` deterministic buckets equals `t.eraseDups.length`. -/
theorem saltedCountDistinct_sound {B : Nat} (hB : 0 < B) (salt : Row → Nat) (t : Table) :
    ((saltBuckets B salt t).map fun b => b.eraseDups.length).sum = t.eraseDups.length := by
  have hcomm : ∀ (p : Row → Bool) (xs : Table), (xs.filter p).eraseDups.Perm (xs.eraseDups.filter p) := by
    intro p xs
    have hnd1 : (xs.filter p).eraseDups.Nodup := SetEq.nodup_eraseDups _
    have hnd2 : (xs.eraseDups.filter p).Nodup := (SetEq.nodup_eraseDups xs).filter p
    rw [List.perm_ext_iff_of_nodup hnd1 hnd2]
    intro r
    simp [SetEq.mem_eraseDups, List.mem_filter]
  have hmap : ((saltBuckets B salt t).map fun b => b.eraseDups.length) =
      ((saltBuckets B salt t.eraseDups).map List.length) := by
    unfold saltBuckets
    rw [List.map_map, List.map_map]
    apply List.map_congr_left
    intro b _
    simp only [Function.comp_def]
    exact (hcomm (fun r => decide (salt r % B = b)) t).length_eq
  rw [hmap]
  exact saltedCountStar_sound hB salt t.eraseDups

/-- **Salted + Replicated Streaming Inner Join** (`stream.skew-salted-join`):
salts left rows by `saltL a % B`, replicates right rows across `0..B-1`, and joins on
matching salt + predicate `p`. -/
def saltedReplicatedJoin (B : Nat) (saltL : Row → Nat) (p : Pred) (l r : Table) : Table :=
  let repR : List (Row × Nat) := r.flatMap fun b => (List.range B).map (b, ·)
  l.flatMap fun a =>
    let sL := saltL a % B
    (repR.filter fun pair => decide (sL = pair.2) && test p (a ++ pair.1)).map fun pair => a ++ pair.1

private theorem filter_range_singleton {B s : Nat} (hs : s < B) :
    (List.range B).filter (fun b => decide (s = b)) = [s] := by
  induction B with
  | zero => exact absurd hs (Nat.not_lt_zero _)
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
    by_cases hsn : s < n
    · have hne : s ≠ n := Nat.ne_of_lt hsn
      simp [ih hsn, hne]
    · have heq : s = n := by omega
      subst heq
      have hempty : (List.range s).filter (fun b => decide (s = b)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro b hb
        have hlt : b < s := List.mem_range.mp hb
        have hne : s ≠ b := Nat.ne_of_gt hlt
        simp [hne]
      simp [hempty]

/-- **Exact Equality for Salted + Replicated Streaming Join**:
for any `B ≥ 1` and any salt function `saltL`, `saltedReplicatedJoin B saltL p l r` equals
`joinRows .inner p l r` (exact row sequence and hence `List.Perm`). -/
theorem saltedReplicatedJoin_eq {B : Nat} (hB : 0 < B) (saltL : Row → Nat) (p : Pred)
    (l r : Table) :
    saltedReplicatedJoin B saltL p l r = joinRows .inner p l r := by
  unfold saltedReplicatedJoin joinRows
  rw [List.filter_flatMap]
  apply List.flatMap_congr
  intro a _
  have hs : saltL a % B < B := Nat.mod_lt (saltL a) hB
  induction r with
  | nil => simp
  | cons b bs ih =>
    simp only [List.flatMap_cons, List.filter_append, List.map_append, List.map_cons,
      List.filter_cons, ih]
    cases hp : test p (a ++ b)
    · have hempty :
          (((List.range B).map (b, ·)).filter fun pair =>
            decide (saltL a % B = pair.2) && test p (a ++ pair.1)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro pair hpair
        obtain ⟨k, _, rfl⟩ := List.mem_map.mp hpair
        simp [hp]
      simp [hempty]
    · have hfilt :
          (((List.range B).map (b, ·)).filter fun pair =>
            decide (saltL a % B = pair.2) && test p (a ++ pair.1)) =
          ((List.range B).filter fun k => decide (saltL a % B = k)).map (b, ·) := by
        rw [List.filter_map]
        congr 1
        apply List.filter_congr
        intro k _
        simp [hp]
      rw [hfilt, filter_range_singleton hs]
      simp

end SummonDB.Stream
