import Mathlib.Algebra.BigOperators.Group.List.Basic
import SummonDB.Statistics.Profile
import SummonDB.Statistics.Calibration
import SummonDB.Statistics.Cardinality

namespace SummonDB.Statistics

/-!
# Uncertainty & Adaptive Statistics (#41–#48)

This module formalizes estimation uncertainty propagation and adaptive statistics decisions,
reusing `CardInterval`, `ColumnDistribution`, `StatProvenance` (`Profile`),
`absError` (`Calibration`), `DAG.Node.cardinality` / `DAG.joinEstimate` (`Cardinality`),
and certified bounds `CardBound` / `DAG.graphCardBound`:

- `#41` Propagated estimation uncertainty (compositional intervals & DAG propagation)
- `#42` Correlated estimation errors (quadrature/comonotonic error bounds & Fréchet–Hoeffding conjunction bounds)
- `#43` Statistics acquisition costs
- `#44` Expected value of additional statistics (Value of Information)
- `#45` Distribution drift measurements
- `#46` Operator-specific estimation error history (q-error & adaptive widening)
- `#47` Worst-case cardinality bounds (bridging `CardInterval` and `CardBound`)
- `#48` Plan sensitivity to estimation errors (cost envelopes, dominance, and worst-case regret)
-/

/-!
## #41 Propagated Estimation Uncertainty (Compositional Intervals)
-/

/-- Width of a cardinality interval (`upper - lower`). -/
def CardInterval.width (iv : CardInterval) : Nat :=
  iv.upper - iv.lower

theorem CardInterval.width_exact (n : Nat) : (CardInterval.exact n).width = 0 := by
  simp [CardInterval.width, CardInterval.exact]

theorem CardInterval.width_add {a b : CardInterval} (ha : a.WF) (hb : b.WF) :
    (CardInterval.add a b).width = a.width + b.width := by
  unfold CardInterval.width CardInterval.add CardInterval.WF at *
  dsimp only
  omega

theorem CardInterval.add_wf {a b : CardInterval} (ha : a.WF) (hb : b.WF) :
    (CardInterval.add a b).WF := by
  unfold CardInterval.add CardInterval.WF at *
  exact ⟨Nat.add_le_add ha.1 hb.1, Nat.add_le_add ha.2 hb.2⟩

theorem CardInterval.mul_wf {a b : CardInterval} (ha : a.WF) (hb : b.WF) :
    (CardInterval.mul a b).WF := by
  unfold CardInterval.mul CardInterval.WF at *
  exact ⟨Nat.mul_le_mul ha.1 hb.1, Nat.mul_le_mul ha.2 hb.2⟩

/-- Selectivity interval in basis points (`0..10000`). -/
structure SelInterval where
  loBp : Nat
  estBp : Nat
  hiBp : Nat
  deriving Repr, DecidableEq

def SelInterval.WF (s : SelInterval) : Prop :=
  s.loBp ≤ s.estBp ∧ s.estBp ≤ s.hiBp ∧ s.hiBp ≤ 10000

/-- Compositional scaling of a cardinality interval by a selectivity interval in basis points. -/
def CardInterval.scaleBySel (iv : CardInterval) (s : SelInterval) : CardInterval :=
  let lo := (iv.lower * s.loBp) / 10000
  let hi := min iv.upper ((iv.upper * s.hiBp + 9999) / 10000)
  let est := (iv.estimate * s.estBp) / 10000
  CardInterval.ofBounds lo est hi

theorem CardInterval.scaleBySel_wf (iv : CardInterval) (s : SelInterval) :
    (iv.scaleBySel s).WF :=
  CardInterval.ofBounds_wf _ _ _

theorem CardInterval.scaleBySel_contains {iv : CardInterval} {s : SelInterval}
    {n k : Nat} (hn : iv.Contains n) (hkLe : k ≤ n)
    (hlo : (n * s.loBp) / 10000 ≤ k) (hhi : k ≤ (n * s.hiBp + 9999) / 10000) :
    (iv.scaleBySel s).Contains k := by
  unfold CardInterval.scaleBySel
  apply CardInterval.ofBounds_contains
  · exact le_trans (Nat.div_le_div_right (Nat.mul_le_mul_right s.loBp hn.1)) hlo
  · exact Nat.le_min.mpr
      ⟨le_trans hkLe hn.2,
       le_trans hhi (Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_right s.hiBp hn.2) 9999))⟩

/-- Sound interval propagation for a generic filter predicate with point estimate `est`. -/
def CardInterval.filterBound (iv : CardInterval) (est : Nat) : CardInterval :=
  CardInterval.ofBounds 0 est iv.upper

theorem CardInterval.filterBound_wf (iv : CardInterval) (est : Nat) :
    (iv.filterBound est).WF :=
  CardInterval.ofBounds_wf _ _ _

theorem CardInterval.filterBound_contains {iv : CardInterval} {t : Table}
    (ht : iv.Contains t.length) (p : Row → Bool) (est : Nat) :
    (iv.filterBound est).Contains (t.filter p).length :=
  CardInterval.ofBounds_contains (Nat.zero_le _) (le_trans (List.length_filter_le p t) ht.2)

/-- Componentwise minimum interval (sound for intersection / semi-join upper bounds). -/
def CardInterval.minInterval (a b : CardInterval) : CardInterval :=
  ⟨min a.lower b.lower, min a.estimate b.estimate, min a.upper b.upper⟩

theorem CardInterval.minInterval_wf {a b : CardInterval} (ha : a.WF) (hb : b.WF) :
    (CardInterval.minInterval a b).WF := by
  unfold CardInterval.minInterval CardInterval.WF at *
  dsimp only
  omega

theorem CardInterval.minInterval_contains {a b : CardInterval} {x y : Nat}
    (ha : a.Contains x) (hb : b.Contains y) :
    (CardInterval.minInterval a b).Contains (min x y) := by
  unfold CardInterval.minInterval CardInterval.Contains at *
  dsimp only
  omega

/-- Sound interval propagation for `OFFSET` / `FETCH` (`LIMIT`). -/
def CardInterval.limit (iv : CardInterval) (off : Nat) (fetch : Option Nat) : CardInterval :=
  let clamp (n : Nat) : Nat := let d := n - off; fetch.elim d (min d)
  CardInterval.ofBounds (clamp iv.lower) (clamp iv.estimate) (clamp iv.upper)

theorem CardInterval.limit_wf (iv : CardInterval) (off : Nat) (fetch : Option Nat) :
    (iv.limit off fetch).WF :=
  CardInterval.ofBounds_wf _ _ _

theorem CardInterval.limit_contains {iv : CardInterval} {n : Nat}
    (hn : iv.Contains n) (off : Nat) (fetch : Option Nat) :
    (iv.limit off fetch).Contains (let d := n - off; fetch.elim d (min d)) := by
  unfold CardInterval.limit
  cases fetch with
  | none =>
    exact CardInterval.ofBounds_contains
      (Nat.sub_le_sub_right hn.1 off)
      (Nat.sub_le_sub_right hn.2 off)
  | some k =>
    exact CardInterval.ofBounds_contains
      (by dsimp only [Option.elim]; have := hn.1; omega)
      (by dsimp only [Option.elim]; have := hn.2; omega)

/-- Compositional interval propagation for relational joins. -/
def CardInterval.join (k : JoinKind) (l r : CardInterval) (est : Nat) : CardInterval :=
  match k with
  | .inner => CardInterval.ofBounds 0 est (l.upper * r.upper)
  | .left _ => CardInterval.ofBounds l.lower (max l.estimate est) (max l.upper (l.upper * r.upper))
  | .right _ => CardInterval.ofBounds r.lower (max r.estimate est) (max r.upper (l.upper * r.upper))
  | .full _ _ =>
    CardInterval.ofBounds (max l.lower r.lower) (max (max l.estimate r.estimate) est)
      (l.upper + r.upper + l.upper * r.upper)
  | .semi => CardInterval.ofBounds 0 (min l.estimate est) l.upper
  | .anti => CardInterval.ofBounds 0 (l.estimate - min l.estimate est) l.upper

theorem CardInterval.join_wf (k : JoinKind) (l r : CardInterval) (est : Nat) :
    (CardInterval.join k l r est).WF := by
  cases k <;> exact CardInterval.ofBounds_wf _ _ _

/-- Compositional `CardInterval` propagation over a single `DAG.Node`, using
`DAG.Node.planStats` (so comprehensive `StatsProvider` refinements apply). -/
def propagateNodeInterval (s : Stats) (base : String → CardInterval)
    (child : Nat → CardInterval) (n : DAG.Node) : CardInterval :=
  let est := (n.planStats s (fun i => { rows := (child i).estimate })).rows
  match n with
  | .values _ t => CardInterval.exact t.length
  | .tableFunctionScan f => CardInterval.exact f.size
  | .scan name => base name
  | .window _ i | .project _ i | .exchange _ i | .sortExchange _ _ i | .tableSpool i => child i
  | .filter _ i | .calc _ _ i => (child i).filterBound est
  | .union _ i j => CardInterval.add (child i) (child j)
  | .intersect _ i j => CardInterval.ofBounds 0 est (min (child i).upper (child j).upper)
  | .minus _ i _ => CardInterval.ofBounds 0 est (child i).upper
  | .join k _ i j => CardInterval.join k (child i) (child j) est
  | .correlate k _ _ i j => CardInterval.join k (child i) (child j) est
  | .aggregate spec i =>
    let sets := spec.sets.getD [List.range spec.keys.length]
    let hi := (sets.map fun ks => if ks.isEmpty then 1 else (child i).upper).sum
    let lo := (sets.map fun ks => if ks.isEmpty then 1 else 0).sum
    CardInterval.ofBounds lo est hi
  | .sort _ off fetch i => (child i).limit off fetch
  | .asofJoin _ i _ | .matchRows _ i | .snapshot _ _ _ i => (child i).filterBound est
  | .uncollect _ _ i => CardInterval.ofBounds 0 est (child i).upper
  | .repeatUnion spec i j =>
    CardInterval.ofBounds (child i).lower est ((child i).upper + spec.limit * (child j).upper)
  | .tableModify name op i =>
    let b := base name
    match op with
    | .insert => CardInterval.add b (child i)
    | .delete => CardInterval.ofBounds (b.lower - (child i).upper) est b.upper
    | .update _ _ => b

theorem propagateNodeInterval_wf (s : Stats) (base : String → CardInterval)
    (child : Nat → CardInterval)
    (hbase : ∀ name, (base name).WF) (hchild : ∀ i, (child i).WF) (n : DAG.Node) :
    (propagateNodeInterval s base child n).WF := by
  cases n with
  | values _ t => exact CardInterval.exact_wf _
  | tableFunctionScan f => exact CardInterval.exact_wf _
  | scan name => exact hbase name
  | window _ i | project _ i | exchange _ i | sortExchange _ _ i | tableSpool i => exact hchild i
  | filter _ i | «calc» _ _ i => exact CardInterval.filterBound_wf _ _
  | union _ i j => exact CardInterval.add_wf (hchild i) (hchild j)
  | intersect _ i j => exact CardInterval.ofBounds_wf _ _ _
  | minus _ i _ => exact CardInterval.ofBounds_wf _ _ _
  | join k _ i j => exact CardInterval.join_wf k _ _ _
  | correlate k _ _ i j => exact CardInterval.join_wf k _ _ _
  | aggregate _ _ => exact CardInterval.ofBounds_wf _ _ _
  | sort _ off fetch i => exact CardInterval.limit_wf _ off fetch
  | asofJoin _ i _ | matchRows _ i | snapshot _ _ _ i => exact CardInterval.filterBound_wf _ _
  | uncollect _ _ i => exact CardInterval.ofBounds_wf _ _ _
  | repeatUnion _ _ _ => exact CardInterval.ofBounds_wf _ _ _
  | tableModify name op i =>
    cases op with
    | insert => exact CardInterval.add_wf (hbase name) (hchild i)
    | delete => exact CardInterval.ofBounds_wf _ _ _
    | update _ _ => exact hbase name

/-!
## #42 Correlated Estimation Errors
-/

/-- Independent (root-sum-of-squares) combination of two error magnitudes. -/
def independentCombinedError (e1 e2 : Nat) : Nat :=
  Nat.sqrt (e1 * e1 + e2 * e2)

/-- Combined error magnitude for two errors `e1, e2` with positive correlation `rhoBp ∈ [0, 10000]`.
Interpolates monotonically from `independentCombinedError e1 e2` (`rhoBp = 0`)
to the worst-case comonotonic sum `e1 + e2` (`rhoBp = 10000`). -/
def correlatedCombinedError (e1 e2 rhoBp : Nat) : Nat :=
  let rho := min rhoBp 10000
  Nat.sqrt (e1 * e1 + e2 * e2 + (2 * e1 * e2 * rho) / 10000)

theorem correlatedCombinedError_zero (e1 e2 : Nat) :
    correlatedCombinedError e1 e2 0 = independentCombinedError e1 e2 := by
  simp [correlatedCombinedError, independentCombinedError]

theorem correlatedCombinedError_full (e1 e2 : Nat) :
    correlatedCombinedError e1 e2 10000 = e1 + e2 := by
  unfold correlatedCombinedError
  dsimp only
  have hmin : min 10000 10000 = 10000 := Nat.min_self 10000
  rw [hmin, Nat.mul_div_cancel _ (by omega : 0 < 10000)]
  have hsq : e1 * e1 + e2 * e2 + 2 * e1 * e2 = (e1 + e2) * (e1 + e2) := by
    have h1 : (e1 + e2) * (e1 + e2) = e1 * e1 + e1 * e2 + (e2 * e1 + e2 * e2) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    have h2 : e2 * e1 = e1 * e2 := Nat.mul_comm e2 e1
    have h3 : 2 * e1 * e2 = e1 * e2 + e1 * e2 := by
      rw [Nat.mul_assoc, Nat.two_mul]
    omega
  rw [hsq, Nat.sqrt_eq]

theorem correlatedCombinedError_mono {e1 e2 r1 r2 : Nat} (h : r1 ≤ r2) :
    correlatedCombinedError e1 e2 r1 ≤ correlatedCombinedError e1 e2 r2 := by
  unfold correlatedCombinedError
  apply Nat.sqrt_le_sqrt
  apply Nat.add_le_add_left
  apply Nat.div_le_div_right
  exact Nat.mul_le_mul_left _ (by omega : min r1 10000 ≤ min r2 10000)

theorem correlatedCombinedError_ge_independent (e1 e2 rhoBp : Nat) :
    independentCombinedError e1 e2 ≤ correlatedCombinedError e1 e2 rhoBp := by
  rw [← correlatedCombinedError_zero]
  exact correlatedCombinedError_mono (Nat.zero_le rhoBp)

theorem correlatedCombinedError_le_sum (e1 e2 rhoBp : Nat) :
    correlatedCombinedError e1 e2 rhoBp ≤ e1 + e2 := by
  rw [← correlatedCombinedError_full e1 e2]
  unfold correlatedCombinedError
  apply Nat.sqrt_le_sqrt
  apply Nat.add_le_add_left
  apply Nat.div_le_div_right
  exact Nat.mul_le_mul_left _ (Nat.min_le_right rhoBp 10000)

/-- Fréchet–Hoeffding lower bound for conjunctive selectivity in basis points (`0..10000`). -/
def frechetConjLowerBp (s1 s2 : Nat) : Nat :=
  (s1 + s2) - 10000

/-- Fréchet–Hoeffding upper bound for conjunctive selectivity in basis points (`0..10000`). -/
def frechetConjUpperBp (s1 s2 : Nat) : Nat :=
  min s1 s2

/-- Independence point estimate for conjunctive selectivity in basis points. -/
def indepConjBp (s1 s2 : Nat) : Nat :=
  (s1 * s2) / 10000

/-- Certified Fréchet–Hoeffding selectivity interval for a conjunction of two predicates
with marginal selectivities `s1, s2 ≤ 10000` (valid under arbitrary correlation). -/
def frechetConjSelInterval (s1 s2 : Nat) : SelInterval :=
  let lo := frechetConjLowerBp s1 s2
  let hi := frechetConjUpperBp s1 s2
  let est := min hi (max lo (indepConjBp s1 s2))
  ⟨lo, est, hi⟩

theorem frechetConjSelInterval_wf {s1 s2 : Nat} (h1 : s1 ≤ 10000) (h2 : s2 ≤ 10000) :
    (frechetConjSelInterval s1 s2).WF := by
  unfold frechetConjSelInterval SelInterval.WF frechetConjLowerBp frechetConjUpperBp
  dsimp only
  omega

/-- Exact Fréchet–Hoeffding cardinality bounds for the conjunction of any two boolean predicates
on any table `t`, regardless of correlation between `p1` and `p2`. -/
theorem frechetConj_table_sound (t : Table) (p1 p2 : Row → Bool) :
    (t.filter p1).length + (t.filter p2).length - t.length ≤
      (t.filter fun r => p1 r && p2 r).length ∧
    (t.filter fun r => p1 r && p2 r).length ≤
      min (t.filter p1).length (t.filter p2).length := by
  induction t with
  | nil => simp
  | cons r rs ih =>
    simp only [List.filter_cons, List.length_cons]
    cases hp1 : p1 r <;> cases hp2 : p2 r <;> simp only [Bool.and_true, Bool.and_false,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega

/-!
## #43 Statistics Acquisition Costs
-/

/-- Candidate statistics collection / refresh actions. -/
inductive StatAction where
  | tableScan (rows : Nat)
  | sample (sampleRows : Nat) (populationRows : Nat)
  | indexDive (probes : Nat)
  | histogramBuild (rows : Nat) (buckets : Nat)
  | extendedStats (rows : Nat) (numCols : Nat)
  deriving Repr, DecidableEq

/-- Linearized I/O + CPU cost model for statistics acquisition actions. -/
structure StatCostModel where
  ioPerRow : Nat := 1
  cpuPerRow : Nat := 1
  sampleOverhead : Nat := 10
  diveCostPerProbe : Nat := 5
  bucketOverhead : Nat := 2
  colFactor : Nat := 2
  deriving Repr, DecidableEq

def StatCostModel.cost (m : StatCostModel) : StatAction → Nat
  | .tableScan rows => rows * (m.ioPerRow + m.cpuPerRow)
  | .sample sampleRows _ => m.sampleOverhead + sampleRows * (m.ioPerRow + m.cpuPerRow)
  | .indexDive probes => probes * m.diveCostPerProbe
  | .histogramBuild rows buckets => rows * (m.ioPerRow + m.cpuPerRow) + buckets * m.bucketOverhead
  | .extendedStats rows numCols => rows * (m.ioPerRow + m.cpuPerRow * numCols * m.colFactor)

def StatCostModel.batchCost (m : StatCostModel) (actions : List StatAction) : Nat :=
  (actions.map m.cost).sum

def StatCostModel.withinBudget (m : StatCostModel) (actions : List StatAction) (budget : Nat) : Bool :=
  decide (m.batchCost actions ≤ budget)

theorem StatCostModel.batchCost_nil (m : StatCostModel) : m.batchCost [] = 0 := rfl

theorem StatCostModel.batchCost_cons (m : StatCostModel) (a : StatAction) (rest : List StatAction) :
    m.batchCost (a :: rest) = m.cost a + m.batchCost rest := rfl

theorem StatCostModel.batchCost_append (m : StatCostModel) (xs ys : List StatAction) :
    m.batchCost (xs ++ ys) = m.batchCost xs + m.batchCost ys := by
  simp [StatCostModel.batchCost, List.map_append, List.sum_append]

theorem StatCostModel.tableScan_mono (m : StatCostModel) {r1 r2 : Nat} (h : r1 ≤ r2) :
    m.cost (.tableScan r1) ≤ m.cost (.tableScan r2) :=
  Nat.mul_le_mul_right _ h

theorem StatCostModel.sample_le_tableScan (m : StatCostModel) {s pop : Nat}
    (h : m.sampleOverhead + s * (m.ioPerRow + m.cpuPerRow) ≤ pop * (m.ioPerRow + m.cpuPerRow)) :
    m.cost (.sample s pop) ≤ m.cost (.tableScan pop) := h

theorem StatCostModel.extendedStats_mono_cols (m : StatCostModel) (rows : Nat)
    {c1 c2 : Nat} (h : c1 ≤ c2) :
    m.cost (.extendedStats rows c1) ≤ m.cost (.extendedStats rows c2) := by
  unfold StatCostModel.cost
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add_left
  exact Nat.mul_le_mul_right m.colFactor (Nat.mul_le_mul_left m.cpuPerRow h)

/-!
## #44 Expected Value of Additional Statistics (Value of Information)
-/

/-- Economic decision model for acquiring an additional statistic. -/
structure StatValueSpec where
  currentExpectedLoss : Nat
  postExpectedLoss : Nat
  queryFrequency : Nat
  acquisitionCost : Nat
  deriving Repr, DecidableEq

/-- Total expected plan-cost savings across `queryFrequency` executions. -/
def StatValueSpec.expectedBenefit (v : StatValueSpec) : Nat :=
  v.queryFrequency * (v.currentExpectedLoss - v.postExpectedLoss)

/-- Net Value of Information (`expectedBenefit - acquisitionCost`). -/
def StatValueSpec.netValue (v : StatValueSpec) : Int :=
  (v.expectedBenefit : Int) - (v.acquisitionCost : Int)

/-- Acquire the statistic iff expected savings strictly exceed acquisition cost. -/
def StatValueSpec.shouldAcquire (v : StatValueSpec) : Bool :=
  decide (v.acquisitionCost < v.expectedBenefit)

theorem StatValueSpec.shouldAcquire_iff_pos_netValue (v : StatValueSpec) :
    v.shouldAcquire = true ↔ 0 < v.netValue := by
  unfold StatValueSpec.shouldAcquire StatValueSpec.netValue
  simp only [decide_eq_true_eq]
  omega

theorem StatValueSpec.no_benefit_of_no_loss_reduction {v : StatValueSpec}
    (h : v.currentExpectedLoss ≤ v.postExpectedLoss) :
    v.expectedBenefit = 0 ∧ v.shouldAcquire = false := by
  have hsub : v.currentExpectedLoss - v.postExpectedLoss = 0 := Nat.sub_eq_zero_of_le h
  simp [StatValueSpec.expectedBenefit, StatValueSpec.shouldAcquire, hsub]

theorem StatValueSpec.zero_freq_not_acquired {v : StatValueSpec}
    (h : v.queryFrequency = 0) :
    v.shouldAcquire = false := by
  unfold StatValueSpec.shouldAcquire StatValueSpec.expectedBenefit
  simp [h]

theorem StatValueSpec.expectedBenefit_mono_freq {cur post cost f1 f2 : Nat} (hf : f1 ≤ f2) :
    (StatValueSpec.mk cur post f1 cost).expectedBenefit ≤
    (StatValueSpec.mk cur post f2 cost).expectedBenefit :=
  Nat.mul_le_mul_right _ hf

/-- Expected benefit from narrowing a cardinality interval from `before` to `after`
under a linear per-row-error sensitivity `costPerRowError`. -/
def intervalNarrowingBenefit (before after : CardInterval)
    (costPerRowError queryFreq : Nat) : Nat :=
  queryFreq * costPerRowError * (before.width - after.width)

theorem intervalNarrowingBenefit_zero_of_wider {before after : CardInterval}
    (h : before.width ≤ after.width) (costPerRowError queryFreq : Nat) :
    intervalNarrowingBenefit before after costPerRowError queryFreq = 0 := by
  unfold intervalNarrowingBenefit
  have hsub : before.width - after.width = 0 := Nat.sub_eq_zero_of_le h
  simp [hsub]

/-!
## #45 Distribution Drift Measurements
-/

/-- L1 distance between two frequency tables over the union of their observed keys. -/
def freqL1Distance (f1 f2 : List (Cell × Nat)) : Nat :=
  let keys := (f1.map Prod.fst ++ f2.map Prod.fst).dedup
  (keys.map fun k => absError (freqLookup f1 k) (freqLookup f2 k)).sum

theorem freqL1Distance_self (f : List (Cell × Nat)) : freqL1Distance f f = 0 := by
  unfold freqL1Distance
  dsimp only
  induction (f.map Prod.fst ++ f.map Prod.fst).dedup with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [absError_self, Nat.zero_add]
    exact ih

theorem absError_triangle (a b c : Nat) : absError a c ≤ absError a b + absError b c := by
  unfold absError
  by_cases h1 : a ≤ c <;> by_cases h2 : a ≤ b <;> by_cases h3 : b ≤ c <;>
    simp [h1, h2, h3] <;> omega

/-- Relative drift of a scalar count in basis points (`0..10000`). -/
def relativeDriftBp (old cur : Nat) : Nat :=
  if old = 0 then
    if cur = 0 then 0 else 10000
  else
    min 10000 ((absError old cur * 10000) / old)

theorem relativeDriftBp_self (n : Nat) : relativeDriftBp n n = 0 := by
  unfold relativeDriftBp
  by_cases h : n = 0
  · simp [h]
  · simp [h, absError_self]

theorem relativeDriftBp_le_10000 (old cur : Nat) : relativeDriftBp old cur ≤ 10000 := by
  unfold relativeDriftBp
  split
  · split <;> omega
  · exact Nat.min_le_left _ _

/-- Row-count drift in basis points between two `ColumnDistribution` snapshots. -/
def distributionRowDriftBp (old cur : ColumnDistribution) : Nat :=
  relativeDriftBp old.rowCount cur.rowCount

/-- NDV drift in basis points between two `ColumnDistribution` snapshots. -/
def distributionNdvDriftBp (old cur : ColumnDistribution) : Nat :=
  relativeDriftBp old.ndv cur.ndv

/-- Null-count drift in basis points between two `ColumnDistribution` snapshots. -/
def distributionNullDriftBp (old cur : ColumnDistribution) : Nat :=
  relativeDriftBp old.nullCount cur.nullCount

/-- Composite distribution drift score in basis points (`0..10000`). -/
def distributionDriftScoreBp (old cur : ColumnDistribution) : Nat :=
  max (distributionRowDriftBp old cur)
    (max (distributionNdvDriftBp old cur) (distributionNullDriftBp old cur))

/-- Trigger a statistics refresh when composite drift meets or exceeds `thresholdBp`. -/
def needsStatsRefresh (old cur : ColumnDistribution) (thresholdBp : Nat) : Bool :=
  decide (thresholdBp ≤ distributionDriftScoreBp old cur)

theorem distributionDriftScoreBp_self (d : ColumnDistribution) :
    distributionDriftScoreBp d d = 0 := by
  simp [distributionDriftScoreBp, distributionRowDriftBp, distributionNdvDriftBp,
    distributionNullDriftBp, relativeDriftBp_self]

theorem distributionDriftScoreBp_le_10000 (old cur : ColumnDistribution) :
    distributionDriftScoreBp old cur ≤ 10000 := by
  unfold distributionDriftScoreBp distributionRowDriftBp distributionNdvDriftBp distributionNullDriftBp
  exact Nat.max_le.mpr ⟨relativeDriftBp_le_10000 _ _,
    Nat.max_le.mpr ⟨relativeDriftBp_le_10000 _ _, relativeDriftBp_le_10000 _ _⟩⟩

theorem needsStatsRefresh_self_false (d : ColumnDistribution) {thr : Nat} (h : 0 < thr) :
    needsStatsRefresh d d thr = false := by
  unfold needsStatsRefresh
  rw [distributionDriftScoreBp_self]
  simp only [decide_eq_false_iff_not]
  omega

/-!
## #46 Operator-Specific Estimation Error History
-/

/-- Coarse operator classes for tracking estimation error history. -/
inductive OperatorKind where
  | scan
  | filter
  | join
  | aggregate
  | sort
  | setOp
  | other
  deriving Repr, DecidableEq

def operatorKindOfNode : DAG.Node → OperatorKind
  | .scan _ | .values _ _ | .tableFunctionScan _ => .scan
  | .filter _ _ | .calc _ _ _ => .filter
  | .join _ _ _ _ | .correlate _ _ _ _ _ | .asofJoin _ _ _ => .join
  | .aggregate _ _ => .aggregate
  | .sort _ _ _ _ | .sortExchange _ _ _ => .sort
  | .union _ _ _ | .intersect _ _ _ | .minus _ _ _ => .setOp
  | _ => .other

/-- A single observed estimation error for an operator class. -/
structure ErrorObservation where
  op : OperatorKind
  estimated : Nat
  actual : Nat
  epoch : Nat := 0
  deriving Repr, DecidableEq

/-- Symmetric q-error in basis points (`10000` = exact `1.0x`).
Floors zeros to `1` so division is always well-defined and symmetric. -/
def qErrorBp (estimated actual : Nat) : Nat :=
  let a := max 1 estimated
  let b := max 1 actual
  (max a b * 10000) / min a b

theorem qErrorBp_self (n : Nat) : qErrorBp n n = 10000 := by
  unfold qErrorBp
  dsimp only
  rw [Nat.max_self, Nat.min_self]
  have hpos : 0 < max 1 n := by omega
  rw [Nat.mul_comm, Nat.mul_div_cancel _ hpos]

theorem qErrorBp_symm (a b : Nat) : qErrorBp a b = qErrorBp b a := by
  unfold qErrorBp
  dsimp only
  rw [Nat.max_comm, Nat.min_comm]

theorem qErrorBp_ge_10000 (a b : Nat) : 10000 ≤ qErrorBp a b := by
  unfold qErrorBp
  dsimp only
  have hmin_pos : 0 < min (max 1 a) (max 1 b) := by omega
  have hle : min (max 1 a) (max 1 b) ≤ max (max 1 a) (max 1 b) := by omega
  have hmul : min (max 1 a) (max 1 b) * 10000 ≤ max (max 1 a) (max 1 b) * 10000 :=
    Nat.mul_le_mul_right 10000 hle
  have hdiv := Nat.div_le_div_right (c := min (max 1 a) (max 1 b)) hmul
  rw [Nat.mul_comm (min _ _) 10000, Nat.mul_div_cancel _ hmin_pos] at hdiv
  exact hdiv

/-- Per-operator historical estimation error store. -/
structure OperatorErrorHistory where
  records : List ErrorObservation := []
  deriving Repr, DecidableEq

def OperatorErrorHistory.empty : OperatorErrorHistory := {}

def OperatorErrorHistory.record (h : OperatorErrorHistory) (obs : ErrorObservation) :
    OperatorErrorHistory :=
  { records := obs :: h.records }

def OperatorErrorHistory.forOp (h : OperatorErrorHistory) (op : OperatorKind) :
    List ErrorObservation :=
  h.records.filter fun r => r.op == op

/-- Worst observed q-error (in basis points) for `op`, defaulting to `10000` (`1.0x`). -/
def OperatorErrorHistory.maxQErrorBp (h : OperatorErrorHistory) (op : OperatorKind) : Nat :=
  (h.forOp op).foldl (fun acc r => max acc (qErrorBp r.estimated r.actual)) 10000

/-- Mean absolute error for `op` (`0` when no observations exist). -/
def OperatorErrorHistory.meanAbsError (h : OperatorErrorHistory) (op : OperatorKind) : Nat :=
  let rs := h.forOp op
  if rs.isEmpty then 0
  else (rs.map fun r => absError r.actual r.estimated).sum / rs.length

private theorem foldl_max_ge_init {α : Type} (xs : List α) (f : α → Nat) (init : Nat) :
    init ≤ xs.foldl (fun acc x => max acc (f x)) init := by
  induction xs generalizing init with
  | nil => exact le_rfl
  | cons x rest ih =>
    simp only [List.foldl_cons]
    exact le_trans (Nat.le_max_left init (f x)) (ih (max init (f x)))

theorem OperatorErrorHistory.maxQErrorBp_ge_10000 (h : OperatorErrorHistory) (op : OperatorKind) :
    10000 ≤ h.maxQErrorBp op :=
  foldl_max_ge_init _ _ 10000

theorem OperatorErrorHistory.forOp_record_other (h : OperatorErrorHistory)
    (obs : ErrorObservation) {op : OperatorKind} (hne : obs.op ≠ op) :
    (h.record obs).forOp op = h.forOp op := by
  simp [OperatorErrorHistory.record, OperatorErrorHistory.forOp, hne]

/-- Adaptively widen a `CardInterval` using the historical worst q-error for `op`. -/
def OperatorErrorHistory.widenInterval (h : OperatorErrorHistory) (op : OperatorKind)
    (iv : CardInterval) : CardInterval :=
  let q := h.maxQErrorBp op
  let lo := (iv.lower * 10000) / q
  let hi := (iv.upper * q + 9999) / 10000
  CardInterval.ofBounds lo iv.estimate hi

theorem OperatorErrorHistory.widenInterval_wf (h : OperatorErrorHistory) (op : OperatorKind)
    (iv : CardInterval) :
    (h.widenInterval op iv).WF :=
  CardInterval.ofBounds_wf _ _ _

/-- Historical widening never loses containment of the true cardinality. -/
theorem OperatorErrorHistory.widenInterval_contains (h : OperatorErrorHistory) (op : OperatorKind)
    {iv : CardInterval} {actual : Nat} (hcon : iv.Contains actual) :
    (h.widenInterval op iv).Contains actual := by
  unfold OperatorErrorHistory.widenInterval
  have hq : 10000 ≤ h.maxQErrorBp op := h.maxQErrorBp_ge_10000 op
  have hqPos : 0 < h.maxQErrorBp op := by omega
  apply CardInterval.ofBounds_contains
  · have hmul : iv.lower * 10000 ≤ iv.lower * h.maxQErrorBp op := Nat.mul_le_mul_left _ hq
    have hdiv : (iv.lower * 10000) / h.maxQErrorBp op ≤ iv.lower := by
      have := Nat.div_le_div_right (c := h.maxQErrorBp op) hmul
      rwa [Nat.mul_div_cancel _ hqPos] at this
    exact le_trans hdiv hcon.1
  · have hmul : iv.upper * 10000 ≤ iv.upper * h.maxQErrorBp op + 9999 :=
      le_trans (Nat.mul_le_mul_left _ hq) (Nat.le_add_right _ _)
    have hdiv : iv.upper ≤ (iv.upper * h.maxQErrorBp op + 9999) / 10000 := by
      have := Nat.div_le_div_right (c := 10000) hmul
      rwa [Nat.mul_div_cancel _ (by omega : 0 < 10000)] at this
    exact le_trans hcon.2 hdiv

/-!
## #47 Worst-Case Cardinality Bounds
-/

/-- Bridge a `CardInterval` to the certified `CardBound` representation. -/
def CardInterval.toCardBound (iv : CardInterval) : CardBound :=
  { lower := iv.lower, upper := some iv.upper }

theorem CardInterval.toCardBound_holds_iff (iv : CardInterval) (t : Table) :
    iv.toCardBound.holds t ↔ iv.Contains t.length := by
  unfold CardInterval.toCardBound CardBound.holds CardInterval.Contains
  simp

/-- Worst-case cardinality upper bound of a `CardInterval`. -/
def CardInterval.worstCase (iv : CardInterval) : Nat :=
  iv.upper

theorem CardInterval.contains_le_worstCase {iv : CardInterval} {n : Nat}
    (h : iv.Contains n) : n ≤ iv.worstCase :=
  h.2

/-- Worst-case join output cardinality bound given upper bounds on both inputs. -/
def worstCaseJoinBound (lUpper rUpper : Nat) : JoinKind → Nat
  | .inner => lUpper * rUpper
  | .left _ => max lUpper (lUpper * rUpper)
  | .right _ => max rUpper (lUpper * rUpper)
  | .full _ _ => lUpper + rUpper + lUpper * rUpper
  | .semi => lUpper
  | .anti => lUpper

theorem worstCaseJoinBound_mono {l1 l2 r1 r2 : Nat} (hl : l1 ≤ l2) (hr : r1 ≤ r2) (k : JoinKind) :
    worstCaseJoinBound l1 r1 k ≤ worstCaseJoinBound l2 r2 k := by
  have hmul : l1 * r1 ≤ l2 * r2 := Nat.mul_le_mul hl hr
  cases k with
  | inner => exact hmul
  | left _ => simp only [worstCaseJoinBound]; omega
  | right _ => simp only [worstCaseJoinBound]; omega
  | full _ _ =>
    simp only [worstCaseJoinBound]
    omega
  | semi => exact hl
  | anti => exact hl

/-- Extract certified `TableBounds` from exact-fresh `ColumnDistribution` profiles
(unverified or stale profiles conservatively map to `CardBound.unknown`). -/
def worstCaseTableBounds (profiles : String → Option ColumnDistribution) : TableBounds :=
  fun name =>
    match profiles name with
    | some d => if d.provenance.isExactFresh then CardBound.exact d.rowCount else CardBound.unknown
    | none => CardBound.unknown

/-- Worst-case root cardinality upper bound for a relational DAG under `tb`. -/
def worstCasePlanUpper? (tb : TableBounds) (g : DAG.Graph) : Option Nat :=
  (DAG.graphCardBound tb g).upper

/-- Soundness of worst-case plan cardinality bounds via `DAG.graphCardBound_sound`. -/
theorem worstCasePlanUpper_sound {tb : TableBounds} {db : DB}
    (hdb : tb.holds db) (g : DAG.Graph) {u : Nat}
    (hu : worstCasePlanUpper? tb g = some u) :
    (DAG.eval db g).length ≤ u :=
  (DAG.graphCardBound_sound tb db hdb g).2 u hu

/-!
## #48 Plan Sensitivity to Estimation Errors
-/

/-- Cost envelope `[minCost, maxCost]` and nominal `pointCost` of a plan across an uncertainty interval. -/
structure PlanCostEnvelope where
  minCost : Nat
  pointCost : Nat
  maxCost : Nat
  deriving Repr, DecidableEq

def PlanCostEnvelope.spread (e : PlanCostEnvelope) : Nat :=
  e.maxCost - e.minCost

/-- Evaluate the cost envelope of a monotone plan cost function over a cardinality interval. -/
def monotonePlanEnvelope (cost : Nat → Nat) (iv : CardInterval) : PlanCostEnvelope :=
  { minCost := cost iv.lower
    pointCost := cost iv.estimate
    maxCost := cost iv.upper }

/-- Sensitivity ratio `maxCost / minCost` in basis points (`10000` = completely insensitive). -/
def planSensitivityRatioBp (e : PlanCostEnvelope) : Nat :=
  if e.minCost = 0 then
    if e.maxCost = 0 then 10000 else 10000 + e.maxCost * 10000
  else
    (e.maxCost * 10000) / e.minCost

/-- Plan `c1` dominates plan `c2` across every cardinality contained in `iv`. -/
def planDominatesOnInterval (c1 c2 : Nat → Nat) (iv : CardInterval) : Prop :=
  ∀ n, iv.Contains n → c1 n ≤ c2 n

/-- Envelope-level sufficient condition for plan dominance: `e1.maxCost ≤ e2.minCost`. -/
def envelopeDominates (e1 e2 : PlanCostEnvelope) : Bool :=
  decide (e1.maxCost ≤ e2.minCost)

/-- Worst-case regret upper bound of choosing plan 1 instead of plan 2. -/
def maxRegretUpperBound (e1 e2 : PlanCostEnvelope) : Nat :=
  e1.maxCost - e2.minCost

/-- True when plan 2 could beat plan 1 somewhere in the uncertainty interval (flip risk). -/
def hasFlipRisk (e1 e2 : PlanCostEnvelope) : Bool :=
  decide (e2.minCost < e1.maxCost)

theorem monotonePlanEnvelope_bounds {cost : Nat → Nat}
    (hmono : ∀ a b, a ≤ b → cost a ≤ cost b) {iv : CardInterval} {n : Nat}
    (hn : iv.Contains n) :
    (monotonePlanEnvelope cost iv).minCost ≤ cost n ∧
    cost n ≤ (monotonePlanEnvelope cost iv).maxCost :=
  ⟨hmono _ _ hn.1, hmono _ _ hn.2⟩

theorem exact_interval_zero_spread (cost : Nat → Nat) (n : Nat) :
    (monotonePlanEnvelope cost (CardInterval.exact n)).spread = 0 := by
  simp [monotonePlanEnvelope, PlanCostEnvelope.spread, CardInterval.exact]

theorem envelopeDominates_implies_planDominates {c1 c2 : Nat → Nat}
    (h1 : ∀ a b, a ≤ b → c1 a ≤ c1 b) (h2 : ∀ a b, a ≤ b → c2 a ≤ c2 b)
    {iv : CardInterval}
    (hdom : envelopeDominates (monotonePlanEnvelope c1 iv) (monotonePlanEnvelope c2 iv) = true) :
    planDominatesOnInterval c1 c2 iv := by
  unfold envelopeDominates monotonePlanEnvelope at hdom
  simp only [decide_eq_true_eq] at hdom
  intro n hn
  exact le_trans (h1 _ _ hn.2) (le_trans hdom (h2 _ _ hn.1))

theorem regret_le_maxRegretUpperBound {c1 c2 : Nat → Nat}
    (h1 : ∀ a b, a ≤ b → c1 a ≤ c1 b) (h2 : ∀ a b, a ≤ b → c2 a ≤ c2 b)
    {iv : CardInterval} {n : Nat} (hn : iv.Contains n) :
    c1 n - c2 n ≤ maxRegretUpperBound (monotonePlanEnvelope c1 iv) (monotonePlanEnvelope c2 iv) := by
  unfold maxRegretUpperBound monotonePlanEnvelope
  dsimp only
  have hc1 : c1 n ≤ c1 iv.upper := h1 _ _ hn.2
  have hc2 : c2 iv.lower ≤ c2 n := h2 _ _ hn.1
  omega

theorem no_flipRisk_implies_zero_regret {e1 e2 : PlanCostEnvelope}
    (h : hasFlipRisk e1 e2 = false) :
    maxRegretUpperBound e1 e2 = 0 := by
  unfold hasFlipRisk maxRegretUpperBound at *
  simp only [decide_eq_false_iff_not] at h
  omega

theorem envelopeDominates_iff_no_flipRisk (e1 e2 : PlanCostEnvelope) :
    envelopeDominates e1 e2 = !hasFlipRisk e1 e2 := by
  unfold envelopeDominates hasFlipRisk
  by_cases h : e1.maxCost ≤ e2.minCost
  · have hlt : ¬ (e2.minCost < e1.maxCost) := by omega
    simp [h, hlt]
  · have hlt : e2.minCost < e1.maxCost := by omega
    simp [h, hlt]

end SummonDB.Statistics
