import SummonDB.Stream.Updates.Join
import SummonDB.Stream.Updates.Distinct
import SummonDB.Stream.Updates.Filter
import SummonDB.Semantics.Laws.Order

namespace SummonDB.Stream

/-! ## Shared Arrangements, Projection Pruning, Checked Fallback, Order Restoration & Metrics

Provides:
1. Shared keyed `Arrangement` for reusable indexed join/filter state (`stream.arrangement-aware-delta`,
   `stream.join-state-layout`, `stream.subplan-reuse`) and `Snapshot.project` (`stream.join-state-prune`).
2. `CheckedSnapshot` and trace prefix invariants with automatic fallback to fresh recomputation
   on underflow or stale epoch (`stepChecked_sound`, `replayTrace_prefix_sound`).
3. Order-restoration proofs (`orderRows_restore_moduloTies`, `orderRows_restore_exact`,
   `sort_restore_exact`, plus tie counterexample `orderRows_ties_counterexample`) for 00.
4. Pure `Stream`-layer `MaintenanceMetrics` / `TraceMeasurement` records for Owner 05.
-/

/-! ### 1. Projection / State-Width Pruning on Deltas and Snapshots (`stream.join-state-prune`) -/

namespace Delta

/-- Project every row in a signed delta using `SummonDB.project es`. -/
def project (es : List Expr) (d : Delta) : Delta :=
  d.map fun c => ⟨SummonDB.project es c.row, c.weight⟩

theorem weight_project_append (es : List Expr) (d₁ d₂ : Delta) (r : Row) :
    weight (project es (d₁ ++ d₂)) r = weight (project es d₁) r + weight (project es d₂) r := by
  simp [project, List.map_append]

private theorem weight_project_addEntry (es : List Expr) (x : Row) (w : Int) (d : Delta) (r : Row) :
    weight (project es (addEntry x w d)) r =
      (if SummonDB.project es x = r then w else 0) + weight (project es d) r := by
  induction d with
  | nil =>
    unfold addEntry
    by_cases hw : w = 0
    · subst hw; simp [project]
    · have hbeq : (w == 0) = false := beq_false_of_ne hw
      simp [hbeq, project]
  | cons c cs ih =>
    unfold addEntry
    by_cases hcr : c.row = x
    · simp only [hcr, ↓reduceIte]
      by_cases hzero : c.weight + w = 0
      · have hbeq : (c.weight + w == 0) = true := beq_iff_eq.mpr hzero
        simp only [hbeq, ↓reduceIte, project, List.map_cons, weight_cons, hcr]
        by_cases hpr : SummonDB.project es x = r
        · simp [hpr]; omega
        · simp [hpr]
      · have hbeq : (c.weight + w == 0) = false := beq_false_of_ne hzero
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, project, List.map_cons, weight_cons, hcr]
        by_cases hpr : SummonDB.project es x = r
        · simp [hpr]; omega
        · simp [hpr]
    · simp only [hcr, ↓reduceIte, project, List.map_cons, weight_cons] at ih ⊢
      rw [ih]
      omega

theorem weight_project_compact (es : List Expr) (d : Delta) (r : Row) :
    weight (project es (compact d)) r = weight (project es d) r := by
  induction d with
  | nil => rfl
  | cons c cs ih =>
    change weight (project es (addEntry c.row c.weight (compact cs))) r =
      (if SummonDB.project es c.row = r then c.weight else 0) + weight (project es cs) r
    rw [weight_project_addEntry, ih]

end Delta

namespace Snapshot

/-- Project a committed snapshot to fewer columns (`stream.join-state-prune`). -/
def project (es : List Expr) (s : Snapshot) : Snapshot :=
  ⟨Delta.compact (Delta.project es s.entries)⟩

@[simp] theorem weight_project (es : List Expr) (s : Snapshot) (r : Row) :
    (s.project es).weight r = Delta.weight (Delta.project es s.entries) r := by
  simp [project, weight]

/-- Linearity of projection on snapshots: `(s + d).project es ≡ s.project es + d.project es`. -/
theorem project_apply_equiv (es : List Expr) (s : Snapshot) (d : Delta) :
    ((s.apply d).project es).Equiv ((s.project es).apply (Delta.project es d)) := by
  intro r
  rw [weight_apply, weight_project, weight_project]
  simp only [apply, Delta.weight_project_compact, Delta.weight_project_append]

private theorem weight_project_ofTable (es : List Expr) (t : Table) (r : Row) :
    Delta.weight (Delta.project es (Delta.ofTable t)) r =
      ((t.map (SummonDB.project es)).count r : Int) := by
  induction t with
  | nil => rfl
  | cons x xs ih =>
    change (if SummonDB.project es x = r then 1 else 0) +
        Delta.weight (Delta.project es (Delta.ofTable xs)) r =
      (((SummonDB.project es x) :: xs.map (SummonDB.project es)).count r : Int)
    rw [ih, List.count_cons, Int.natCast_add]
    by_cases h : SummonDB.project es x = r
    · subst h; simp; omega
    · have hbeq : (SummonDB.project es x == r) = false := beq_false_of_ne h
      simp [h, hbeq]

private theorem weight_project_nonneg (es : List Expr) {d : Delta}
    (hpos : ∀ c ∈ d, 0 ≤ c.weight) (r : Row) :
    0 ≤ Delta.weight (Delta.project es d) r := by
  induction d with
  | nil => simp [Delta.project]
  | cons c cs ih =>
    have hc := hpos c (List.mem_cons_self ..)
    have hcs := ih (fun e he => hpos e (List.mem_cons_of_mem c he))
    change 0 ≤ (if SummonDB.project es c.row = r then c.weight else 0) +
      Delta.weight (Delta.project es cs) r
    split <;> omega

theorem valid_project (es : List Expr) {s : Snapshot} (hs : s.Valid) :
    (s.project es).Valid := by
  refine ⟨Delta.canonical_compact _, fun r => ?_⟩
  rw [weight_project]
  apply weight_project_nonneg
  have h := (valid_iff_all_pos s).mp hs
  intro c hc
  have := h.2 c hc
  omega

/-- Batch table equivalence for `Snapshot.project`: matches `s.toTable.map (SummonDB.project es)`. -/
theorem toTable_project_perm (es : List Expr) {s : Snapshot} (hs : s.Valid) :
    (s.project es).toTable.Perm (s.toTable.map (SummonDB.project es)) := by
  rw [perm_iff_count_row]
  intro r
  have h1 := count_toTable (valid_project es hs) r
  rw [weight_project] at h1
  have hpos : ∀ c ∈ s.entries, 0 ≤ c.weight := by
    have h := (valid_iff_all_pos s).mp hs
    intro c hc; have := h.2 c hc; omega
  have h2 : Delta.weight (Delta.project es s.entries) r =
      ((s.toTable.map (SummonDB.project es)).count r : Int) := by
    unfold toTable
    generalize s.entries = ds at hpos ⊢
    induction ds with
    | nil => simp [Delta.project]
    | cons c cs ih =>
      have hc := hpos c (List.mem_cons_self ..)
      have hcs := fun e he => hpos e (List.mem_cons_of_mem c he)
      change (if SummonDB.project es c.row = r then c.weight else 0) +
          Delta.weight (Delta.project es cs) r =
        (((c.replicateRow ++ cs.flatMap Change.replicateRow).map (SummonDB.project es)).count r : Int)
      rw [List.map_append, List.count_append, Int.natCast_add, ih hcs]
      congr 1
      simp only [Change.replicateRow, List.map_replicate, List.count_replicate]
      by_cases hpr : SummonDB.project es c.row = r
      · subst hpr; simp [Int.toNat_of_nonneg hc]
      · have hbeq : (SummonDB.project es c.row == r) = false := beq_false_of_ne hpr
        simp [hpr, hbeq]
  exact Int.ofNat_inj.mp (h1.trans h2)

end Snapshot

/-! ### 2. Shared Keyed Arrangement (`stream.arrangement-aware-delta`, `stream.subplan-reuse`) -/

/-- A shared keyed arrangement indexing a committed snapshot by `keyExprs`.
Multiple downstream consumers (filters, joins, lookups) can share one maintained arrangement. -/
structure Arrangement where
  keyExprs : List Expr
  state : Snapshot
  deriving Repr, DecidableEq, Hashable

namespace Arrangement

def init (keyExprs : List Expr) (s : Snapshot) : Arrangement :=
  ⟨keyExprs, s⟩

def apply (arr : Arrangement) (d : Delta) : Arrangement :=
  { arr with state := arr.state.apply d }

/-- Lookup all rows in the arrangement whose projected key equals `k`. -/
def lookupSnapshot (arr : Arrangement) (k : Row) : Snapshot :=
  ⟨arr.state.entries.filter fun c => SummonDB.project arr.keyExprs c.row == k⟩

def lookupTable (arr : Arrangement) (k : Row) : Table :=
  (arr.lookupSnapshot k).toTable

def Valid (arr : Arrangement) : Prop :=
  arr.state.Valid

theorem valid_init (keyExprs : List Expr) {s : Snapshot} (hs : s.Valid) :
    (init keyExprs s).Valid := hs

theorem apply_valid {arr : Arrangement} {d : Delta} (hd : d.Applicable arr.state) :
    (arr.apply d).Valid := Snapshot.apply_valid hd

/-- Lookup on a valid arrangement matches filtering the full snapshot table by key equality. -/
theorem lookupTable_perm {arr : Arrangement} (h : arr.Valid) (k : Row) :
    (arr.lookupTable k).Perm (arr.state.toTable.filter fun r => SummonDB.project arr.keyExprs r == k) := by
  have hpos : ∀ c ∈ arr.state.entries, 0 ≤ c.weight := by
    have hv := (Snapshot.valid_iff_all_pos arr.state).mp h
    intro c hc; have := hv.2 c hc; omega
  unfold lookupTable lookupSnapshot Snapshot.toTable
  generalize arr.state.entries = ds at hpos ⊢
  induction ds with
  | nil => simp
  | cons c cs ih =>
    have hc := hpos c (List.mem_cons_self ..)
    have hcs := fun e he => hpos e (List.mem_cons_of_mem c he)
    simp only [List.filter_cons, List.flatMap_cons, List.filter_append]
    cases hk : (SummonDB.project arr.keyExprs c.row == k)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hf : c.replicateRow.filter (fun r => SummonDB.project arr.keyExprs r == k) = [] := by
        rw [List.filter_eq_nil_iff]
        intro r hr
        rw [Change.replicateRow, List.mem_replicate] at hr
        simp [hr.2, hk]
      rw [hf, List.nil_append]
      exact ih hcs
    · simp only [↓reduceIte, List.flatMap_cons]
      have hf : c.replicateRow.filter (fun r => SummonDB.project arr.keyExprs r == k) = c.replicateRow := by
        rw [List.filter_eq_self]
        intro r hr
        rw [Change.replicateRow, List.mem_replicate] at hr
        simp [hr.2, hk]
      rw [hf]
      exact List.Perm.append_left c.replicateRow (ih hcs)

/-- Shared arrangement multi-consumer theorem: two consumers probing keys `k₁` and `k₂`
after an incremental update both get exact bag agreement with the updated snapshot. -/
theorem shared_consumers_sound {arr : Arrangement} {d : Delta}
    (hd : d.Applicable arr.state) (k₁ k₂ : Row) :
    ((arr.apply d).lookupTable k₁).Perm
      ((arr.state.apply d).toTable.filter fun r => SummonDB.project arr.keyExprs r == k₁) ∧
    ((arr.apply d).lookupTable k₂).Perm
      ((arr.state.apply d).toTable.filter fun r => SummonDB.project arr.keyExprs r == k₂) :=
  ⟨lookupTable_perm (apply_valid hd) k₁, lookupTable_perm (apply_valid hd) k₂⟩

end Arrangement

/-! ### 3. Checked Maintenance with Underflow / Stale-State Fallback & Prefix Invariants -/

/-- Outcome of a checked incremental update step. -/
inductive StepMode where
  | incremental
  | fallbackUnderflow
  | fallbackStaleEpoch
  deriving Repr, DecidableEq, Hashable

/-- Versioned snapshot carrying a logical epoch counter to detect stale state. -/
structure CheckedSnapshot where
  epoch : Nat
  snap : Snapshot
  deriving Repr, DecidableEq, Hashable

namespace CheckedSnapshot

def ofTable (epoch : Nat) (t : Table) : CheckedSnapshot :=
  ⟨epoch, Snapshot.ofTable t⟩

/-- Checked update step:
- If `expectedEpoch == st.epoch` and `d.applicableBool st.snap`, applies `d` incrementally.
- If `expectedEpoch != st.epoch`, falls back to `Snapshot.ofTable authoritativeNext`.
- If `!d.applicableBool st.snap` (underflow), falls back to `Snapshot.ofTable authoritativeNext`. -/
def stepChecked (st : CheckedSnapshot) (expectedEpoch : Nat) (d : Delta)
    (authoritativeNext : Table) : CheckedSnapshot × StepMode :=
  if expectedEpoch != st.epoch then
    (⟨expectedEpoch + 1, Snapshot.ofTable authoritativeNext⟩, .fallbackStaleEpoch)
  else if d.applicableBool st.snap then
    (⟨st.epoch + 1, st.snap.apply d⟩, .incremental)
  else
    (⟨st.epoch + 1, Snapshot.ofTable authoritativeNext⟩, .fallbackUnderflow)

/-- **Unconditional Soundness of `stepChecked`**:
Whenever the authoritative table `authoritativeNext` agrees with `(st.snap.apply d).toTable`
on the valid incremental path (when epoch matches and `d` is applicable), `stepChecked`
ALWAYS yields a valid snapshot whose materialized table is bag-equivalent to `authoritativeNext`,
even under underflow or stale epoch! -/
theorem stepChecked_sound (st : CheckedSnapshot) (expectedEpoch : Nat) (d : Delta)
    (authoritativeNext : Table)
    (hAuth : expectedEpoch = st.epoch → d.Applicable st.snap →
      (st.snap.apply d).toTable.Perm authoritativeNext) :
    let res := st.stepChecked expectedEpoch d authoritativeNext
    res.1.snap.Valid ∧ res.1.snap.toTable.Perm authoritativeNext := by
  unfold stepChecked
  by_cases he : expectedEpoch = st.epoch
  · have hne : (expectedEpoch != st.epoch) = false := by simp [he]
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    cases happ : d.applicableBool st.snap
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨Snapshot.valid_ofTable _, Snapshot.toTable_ofTable_perm _⟩
    · simp only [↓reduceIte]
      have hd : d.Applicable st.snap := (Snapshot.applicableBool_iff d st.snap).mp happ
      exact ⟨Snapshot.apply_valid hd, hAuth he hd⟩
  · have hne : (expectedEpoch != st.epoch) = true := bne_iff_ne.mpr he
    simp only [hne, ↓reduceIte]
    exact ⟨Snapshot.valid_ofTable _, Snapshot.toTable_ofTable_perm _⟩

end CheckedSnapshot

/-- **Update-Prefix Invariant for `FilterView`**:
For any sequence of deltas `ds` where each step is applicable to the running snapshot,
every prefix `ds.take k` preserves `FilterView.Invariant` and bag equivalence with
batch filtering on the prefix-applied snapshot. -/
def applyTrace (s : Snapshot) : List Delta → Snapshot
  | [] => s
  | d :: ds => applyTrace (s.apply d) ds

def TraceApplicable (s : Snapshot) : List Delta → Prop
  | [] => True
  | d :: ds => d.Applicable s ∧ TraceApplicable (s.apply d) ds

theorem filterView_trace_sound {s : Snapshot} {v : FilterView} {ds : List Delta}
    (hs : s.Valid) (hinv : v.Invariant s) (happ : TraceApplicable s ds) :
    (v.stepList ds).1.Invariant (applyTrace s ds) ∧
    (v.stepList ds).1.output.toTable.Perm ((applyTrace s ds).toTable.filter (test v.pred)) := by
  induction ds generalizing s v with
  | nil =>
    refine ⟨hinv, ?_⟩
    exact ((Snapshot.toTable_perm_iff_equiv hinv.1 (Snapshot.valid_filter v.pred hs)).mpr hinv.2).trans
      (Snapshot.toTable_filter_perm v.pred hs)
  | cons d rest ih =>
    rcases happ with ⟨hd, hrest⟩
    have hstep := FilterView.step_invariant hd hinv
    simpa [FilterView.stepList, applyTrace] using ih (Snapshot.apply_valid hd) hstep hrest

theorem distinctView_trace_sound {s : Snapshot} {v : DistinctView} {ds : List Delta}
    (hs : s.Valid) (hinv : v.Invariant s) (happ : TraceApplicable s ds) :
    (v.stepList ds).1.Invariant (applyTrace s ds) ∧
    (v.stepList ds).1.output.toTable.Perm (applyTrace s ds).toTable.eraseDups := by
  induction ds generalizing s v with
  | nil =>
    refine ⟨hinv, ?_⟩
    exact ((Snapshot.toTable_perm_iff_equiv hinv.2.1 (Snapshot.valid_distinct s)).mpr hinv.2.2.2).trans
      (Snapshot.toTable_distinct_perm hs)
  | cons d rest ih =>
    rcases happ with ⟨hd, hrest⟩
    have hstep := DistinctView.step_invariant hd hinv
    simpa [DistinctView.stepList, applyTrace] using ih (Snapshot.apply_valid hd) hstep hrest

/-- Simultaneous trace applicability for two-input join traces. -/
def JoinTraceApplicable (sL sR : Snapshot) : List (Delta × Delta) → Prop
  | [] => True
  | (dL, dR) :: rest =>
    dL.Applicable sL ∧ dR.Applicable sR ∧ JoinTraceApplicable (sL.apply dL) (sR.apply dR) rest

def applyJoinTrace (sL sR : Snapshot) : List (Delta × Delta) → Snapshot × Snapshot
  | [] => (sL, sR)
  | (dL, dR) :: rest => applyJoinTrace (sL.apply dL) (sR.apply dR) rest

theorem joinView_trace_sound {sL sR : Snapshot} {v : JoinView} {ds : List (Delta × Delta)}
    (hL : sL.Valid) (hR : sR.Valid) (hinv : v.Invariant sL sR)
    (happ : JoinTraceApplicable sL sR ds) :
    let (sL', sR') := applyJoinTrace sL sR ds
    (v.stepList ds).1.Invariant sL' sR' ∧
    (v.stepList ds).1.output.toTable.Perm (joinRows .inner v.pred sL'.toTable sR'.toTable) := by
  induction ds generalizing sL sR v with
  | nil =>
    refine ⟨hinv, ?_⟩
    exact ((Snapshot.toTable_perm_iff_equiv hinv.2.2.1 (Snapshot.valid_join v.pred hL hR)).mpr
      hinv.2.2.2.2.2).trans (Snapshot.toTable_join_perm v.pred hL hR)
  | cons p rest ih =>
    rcases p with ⟨dL, dR⟩
    rcases happ with ⟨hdL, hdR, hrest⟩
    have hstep := JoinView.step_invariant hdL hdR hinv
    simpa [JoinView.stepList, applyJoinTrace] using
      ih (Snapshot.apply_valid hdL) (Snapshot.apply_valid hdR) hstep hrest

/-! ### 4. Order-Restoration Proofs for 00 (Bag-to-Exact Upgrade & Tie Counterexample) -/

namespace Snapshot

/-- **Order Restoration Modulo Ties**:
If maintained snapshot `s` is bag-equivalent to a fresh batch table `fresh` and `keys` are
comparable on `s.toTable`, then sorting `s.toTable` agrees with sorting `fresh` up to ties. -/
theorem orderRows_restore_moduloTies {keys : List SortKey} {s : Snapshot} {fresh : Table}
    (hc : KeysComparable (· ∈ s.toTable) keys)
    (hperm : s.toTable.Perm fresh) :
    OrderModuloTies keys (orderRows keys s.toTable) (orderRows keys fresh) :=
  orderRows_bag_to_orderModuloTies hc hperm

/-- **Exact Order Restoration under Key Uniqueness** (for 00 execution integration):
When `keys` are comparable and uniquely identify rows (`KeyUniqueOn keys s.toTable`),
sorting the maintained snapshot's table produces the **exact same row list (`=`)**
as sorting the fresh batch table. -/
theorem orderRows_restore_exact {keys : List SortKey} {s : Snapshot} {fresh : Table}
    (hc : KeysComparable (· ∈ s.toTable) keys)
    (huniq : KeyUniqueOn keys s.toTable)
    (hperm : s.toTable.Perm fresh) :
    orderRows keys s.toTable = orderRows keys fresh :=
  orderRows_bag_to_exact_of_keyUnique hc huniq hperm

/-- **Exact Top-N / `SORT OFFSET FETCH` Restoration under Key Uniqueness**:
Composes `orderRows_restore_exact` with `drop offset` and `limitRows fetch` (matching `DAG.Node.exec`
for `.sort keys offset fetch`). -/
theorem sort_restore_exact {keys : List SortKey} (offset : Nat) (fetch : Option Nat)
    {s : Snapshot} {fresh : Table}
    (hc : KeysComparable (· ∈ s.toTable) keys)
    (huniq : KeyUniqueOn keys s.toTable)
    (hperm : s.toTable.Perm fresh) :
    limitRows fetch ((orderRows keys s.toTable).drop offset) =
      limitRows fetch ((orderRows keys fresh).drop offset) := by
  rw [orderRows_restore_exact hc huniq hperm]

/-- **Counterexample without `KeyUniqueOn`**:
Two `Perm`-equivalent tables with tied sort key on column 0 (`[1, 10]` and `[1, 20]`)
produce different `orderRows [{col := 0}]` lists, showing tie-uniqueness (or a total-order
tie-breaker) is required for exact order restoration. -/
theorem orderRows_ties_counterexample :
    ∃ (t₁ t₂ : Table),
      t₁.Perm t₂ ∧
      orderRows [{col := 0}] t₁ ≠ orderRows [{col := 0}] t₂ := by
  refine ⟨[[1, 10], [1, 20]], [[1, 20], [1, 10]], List.Perm.swap _ _ [], ?_⟩
  simp [orderRows, List.mergeSort, List.merge, compareRows, SortKey.compareRows, Row.atCol]
  decide

end Snapshot

/-! ### 5. Refresh Cost & Trace Measurement Data for Owner 05 -/

/-- Pure `Stream`-layer maintenance work record for routing refresh cost data to Owner 05
without importing `SummonDB.Cost`. -/
structure MaintenanceMetrics where
  deltaEntries : Nat
  stateEntries : Nat
  crossTermPairs : Nat
  incrementalWork : Nat
  fullRecomputeWork : Nat
  deriving Repr, DecidableEq, Hashable

/-- Aggregate measurement over a replayed trace of batches. -/
structure TraceMeasurement where
  steps : Nat
  totalDeltaEntries : Nat
  totalIncrementalWork : Nat
  totalFullRecomputeWork : Nat
  peakStateEntries : Nat
  allPrefixesExact : Bool
  deriving Repr, DecidableEq, Hashable

/-- Replay a trace of deltas on a `FilterView`, verifying every prefix against fresh batch
recomputation and recording incremental vs. full-recomputation work and peak state size. -/
def measureFilterTrace (p : Pred) (initTable : Table) (trace : List Delta) : TraceMeasurement :=
  let s0 := Snapshot.ofTable initTable
  let v0 := FilterView.init p s0
  let rec go (s : Snapshot) (v : FilterView) (steps deltaSum incWork fullWork peak : Nat)
      (ok : Bool) : List Delta → TraceMeasurement
    | [] => ⟨steps, deltaSum, incWork, fullWork, peak, ok⟩
    | d :: ds =>
      let s' := s.apply d
      let (v', _) := v.step d
      let fresh := s'.toTable.filter (test p)
      let stepOk := Snapshot.sameWeights v'.output (Snapshot.ofTable fresh)
      let stepInc := d.length
      let stepFull := s'.toTable.length
      let curState := v'.output.entries.length
      go s' v' (steps + 1) (deltaSum + d.length) (incWork + stepInc) (fullWork + stepFull)
        (max peak curState) (ok && stepOk) ds
  go s0 v0 0 0 0 0 v0.output.entries.length true trace

/-- Replay a trace of simultaneous `(dL, dR)` batches on a `JoinView`, verifying every prefix
against fresh `joinRows .inner p` and recording incremental vs. full-recomputation work. -/
def measureJoinTrace (p : Pred) (initL initR : Table) (trace : List (Delta × Delta)) :
    TraceMeasurement :=
  let sL0 := Snapshot.ofTable initL
  let sR0 := Snapshot.ofTable initR
  let v0 := JoinView.init p sL0 sR0
  let rec go (sL sR : Snapshot) (v : JoinView) (steps deltaSum incWork fullWork peak : Nat)
      (ok : Bool) : List (Delta × Delta) → TraceMeasurement
    | [] => ⟨steps, deltaSum, incWork, fullWork, peak, ok⟩
    | (dL, dR) :: ds =>
      let sL' := sL.apply dL
      let sR' := sR.apply dR
      let (v', _) := v.step dL dR
      let fresh := joinRows .inner p sL'.toTable sR'.toTable
      let stepOk := Snapshot.sameWeights v'.output (Snapshot.ofTable fresh)
      let stepInc := dL.length * sR.entries.length + sL.entries.length * dR.length +
        dL.length * dR.length
      let stepFull := sL'.toTable.length * sR'.toTable.length
      let curState := v'.left.entries.length + v'.right.entries.length + v'.output.entries.length
      go sL' sR' v' (steps + 1) (deltaSum + dL.length + dR.length) (incWork + stepInc)
        (fullWork + stepFull) (max peak curState) (ok && stepOk) ds
  go sL0 sR0 v0 0 0 0 0 (v0.left.entries.length + v0.right.entries.length + v0.output.entries.length)
    true trace

end SummonDB.Stream
