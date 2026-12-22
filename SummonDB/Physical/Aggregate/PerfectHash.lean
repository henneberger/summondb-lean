import SummonDB.Physical.Policy
import SummonDB.Statistics.Cardinality
import SummonDB.DAG.Traversal

namespace SummonDB.Physical

/-!
## Low-NDV Perfect-Hash Grouped Aggregation Planning

Plans direct-addressed / perfect-hash grouped aggregation when an aggregate node
groups solely on plain column references with non-distinct, unfiltered standard
aggregate functions, and either:
- the estimated number of output groups is at most `4096`, or
- the sum of per-key required bit widths derived from column statistics
  (`ColumnStats.lower`/`upper` or `distinct`) is at most `18` bits (`≤ 262144` slots).
-/

/-- Safe upper cap on per-key bit width returned by `bitsForRange`. -/
def maxKeyBits : Nat := 64

/-- Maximum estimated output groups to qualify by cardinality alone. -/
def maxPerfectHashGroups : Nat := 4096

/-- Maximum total packed key bit width (`2^18 = 262144` hash slots). -/
def maxPerfectHashBits : Nat := 18

/-- At most 1 GiB of 256 KiB blocks, with 16000 sums and two bitmaps per block.
    Reserve one slot for the NULL key. The adapter also checks the actual block
    size, directory overhead and per-operator memory limit. -/
def maxDenseSumSlots : Nat := (2 ^ 12) * 16000 - 1

/-- Select a dense SUM only for a single direct key and value. The adapter
    supplies exact BIGINT bounds and DECIMAL(15,2) type facts. Estimated
    row counts affect only the price of initializing and scanning the array. -/
def planDenseSum (spec : Grouping) (inputRows : Nat)
    (bigintRange : Nat → Option (Nat × Nat)) (decimalValue : Nat → Bool) :
    Option (Nat × Nat) := do
  let ⟨[.col key], none, [⟨.sum (.col value), false, .const true, []⟩]⟩ := spec | none
  let (lo, hi) ← bigintRange key
  guard (lo ≤ hi && hi < 2^63 && decimalValue value)
  let slots := hi - lo + 1
  guard (2^maxPerfectHashBits < slots && slots ≤ maxDenseSumSlots && slots ≤ 2 * inputRows)
  return (lo, hi)

/-- Physical planning decision for low-NDV perfect-hash grouped aggregation. -/
structure PerfectHashAggDecision where
  groupCols : List Nat
  estimatedGroups : Nat
  requiredBits : List Nat
  deriving Repr, DecidableEq, Hashable

/-- Minimum bit width `b ≥ 1` such that `2^b > span`, capped safely at `maxKeyBits`. -/
def bitsForRange (span : Nat) : Nat :=
  min maxKeyBits (Nat.log2 span + 1)

theorem bitsForRange_pos (span : Nat) : 1 ≤ bitsForRange span := by
  unfold bitsForRange maxKeyBits
  omega

theorem bitsForRange_le_max (span : Nat) : bitsForRange span ≤ maxKeyBits :=
  Nat.min_le_left _ _

theorem lt_two_pow_bitsForRange (span : Nat) (h : span < 2 ^ maxKeyBits) :
    span < 2 ^ bitsForRange span := by
  unfold bitsForRange
  by_cases h0 : span = 0
  · subst h0
    simp [maxKeyBits]
    decide
  · have hlt : Nat.log2 span < maxKeyBits := (Nat.log2_lt h0).mpr h
    have hmin : min maxKeyBits (Nat.log2 span + 1) = Nat.log2 span + 1 :=
      Nat.min_eq_right (by omega)
    rw [hmin]
    exact (Nat.log2_lt h0).mp (Nat.lt_succ_self _)

theorem bitsForRange_minimal (span b : Nat) (hb1 : 1 ≤ b) (hspan : span < 2 ^ b) :
    bitsForRange span ≤ b := by
  unfold bitsForRange
  by_cases h0 : span = 0
  · subst h0
    simp [Nat.log2]
    exact Nat.le_trans (Nat.min_le_right _ _) hb1
  · have hlt : Nat.log2 span < b := (Nat.log2_lt h0).mpr hspan
    exact Nat.le_trans (Nat.min_le_right _ _) (by omega)

/-- Supported aggregate functions for perfect-hash grouped aggregation. -/
def isSupportedAggFn : Aggregate → Bool
  | .count | .countExpr _ | .sum _ | .min _ | .max _ | .avg _ => true

/-- Eligibility predicate for a single aggregate call: non-distinct, unfiltered,
    and using a supported aggregate function. -/
def isSupportedAggCall (c : AggCall) : Bool :=
  !c.distinct && c.filter == .const true && isSupportedAggFn c.fn

/-- Extract plain column indices from a grouping key list, failing if any key
    is not a direct `Expr.col k`. -/
def extractPlainColKeys : List Expr → Option (List Nat)
  | [] => some []
  | .col k :: rest => (extractPlainColKeys rest).map (k :: ·)
  | _ :: _ => none

theorem extractPlainColKeys_sound {es : List Expr} {cols : List Nat}
    (h : extractPlainColKeys es = some cols) :
    es = cols.map Expr.col := by
  induction es generalizing cols with
  | nil =>
    simp [extractPlainColKeys] at h
    subst h
    rfl
  | cons e rest ih =>
    cases e with
    | col k =>
      simp only [extractPlainColKeys] at h
      cases hrest : extractPlainColKeys rest with
      | none => simp [hrest] at h
      | some restCols =>
        simp [hrest] at h
        subst h
        simp [ih hrest]
    | abs _ | lit _ | add _ _ | mul _ _ | call _ _ _ =>
      simp [extractPlainColKeys] at h

/-- Ceiling of a non-negative rational value as a `Nat` (clamped at `0` for non-positive values). -/
private def ratCeilNat (q : ℚ) : Nat :=
  if q.num ≤ 0 then 0 else (q.num.toNat + q.den - 1) / q.den

/-- Estimate required bit width for a single grouping column from its `ColumnStats`
    (`lower`/`upper` range when valid, falling back to `distinct`). -/
def columnRequiredBits? (cs : ColumnStats) : Option Nat :=
  match cs.lower, cs.upper with
  | some lo, some hi =>
    if lo ≤ hi then
      some (bitsForRange (ratCeilNat (hi - lo)))
    else
      cs.distinct.map fun ndv => bitsForRange (ndv - 1)
  | _, _ =>
    cs.distinct.map fun ndv => bitsForRange (ndv - 1)

theorem columnRequiredBits?_bounds {cs : ColumnStats} {b : Nat}
    (h : columnRequiredBits? cs = some b) :
    1 ≤ b ∧ b ≤ maxKeyBits := by
  unfold columnRequiredBits? at h
  cases hlo : cs.lower <;> cases hhi : cs.upper <;> simp [hlo, hhi] at h
  · rcases h with ⟨_, _, rfl⟩
    exact ⟨bitsForRange_pos _, bitsForRange_le_max _⟩
  · rcases h with ⟨_, _, rfl⟩
    exact ⟨bitsForRange_pos _, bitsForRange_le_max _⟩
  · rcases h with ⟨_, _, rfl⟩
    exact ⟨bitsForRange_pos _, bitsForRange_le_max _⟩
  · split at h
    · cases h
      exact ⟨bitsForRange_pos _, bitsForRange_le_max _⟩
    · simp at h
      rcases h with ⟨_, _, rfl⟩
      exact ⟨bitsForRange_pos _, bitsForRange_le_max _⟩

private def planStatsOrigin (ps : PlanStats) (col : Nat) : Option (String × Nat) :=
  match ps.origins with
  | some os => os[col]?.join
  | none => ps.identitySource.map (·, col)

/-- Fallback origin resolution walking the DAG when `PlanStats.origins` is not populated. -/
private def traceOrigin (g : DAG.Graph) : Nat → Nat → Nat → Option (String × Nat)
  | 0, _, _ => none
  | fuel + 1, idx, col =>
    match g[idx]? with
    | some (.scan name) => some (name, col)
    | some (.filter _ i)
    | some (.sort _ _ _ i)
    | some (.exchange _ i)
    | some (.sortExchange _ _ i)
    | some (.tableSpool i)
    | some (.snapshot _ _ _ i)
    | some (.minus _ i _)
    | some (.intersect _ i _) =>
      traceOrigin g fuel (idx + 1 + i) col
    | some (.project es i)
    | some (.calc _ es i) =>
      match es[col]? with
      | some (.col k) => traceOrigin g fuel (idx + 1 + i) k
      | _ => none
    | _ => none

/-- Look up the required bit width for grouping column `col` of the child node. -/
def keyRequiredBits? (stats : Stats) (g : DAG.Graph) (childIdx : Nat)
    (childStats : PlanStats) (col : Nat) : Option Nat :=
  let origin? := (planStatsOrigin childStats col).orElse fun _ =>
    traceOrigin g g.length childIdx col
  origin?.bind fun (tbl, srcCol) => columnRequiredBits? (stats.columns tbl srcCol)

private theorem keyRequiredBits?_bounds {stats : Stats} {g : DAG.Graph}
    {childIdx : Nat} {childStats : PlanStats} {col b : Nat}
    (h : keyRequiredBits? stats g childIdx childStats col = some b) :
    1 ≤ b ∧ b ≤ maxKeyBits := by
  unfold keyRequiredBits? at h
  cases ho : ((planStatsOrigin childStats col).orElse fun _ =>
      traceOrigin g g.length childIdx col) with
  | none => simp [ho] at h
  | some orig =>
    simp [ho] at h
    exact columnRequiredBits?_bounds h

private def sequenceOptions : List (Option Nat) → Option (List Nat)
  | [] => some []
  | none :: _ => none
  | some b :: rest => (sequenceOptions rest).map (b :: ·)

private theorem sequenceOptions_length {xs : List (Option Nat)} {bs : List Nat}
    (h : sequenceOptions xs = some bs) :
    bs.length = xs.length := by
  induction xs generalizing bs with
  | nil =>
    simp [sequenceOptions] at h
    subst h
    rfl
  | cons x rest ih =>
    cases x with
    | none => simp [sequenceOptions] at h
    | some b =>
      simp only [sequenceOptions] at h
      cases hrest : sequenceOptions rest with
      | none => simp [hrest] at h
      | some restBs =>
        simp [hrest] at h
        subst h
        simp [ih hrest]

private theorem sequenceOptions_mem {xs : List (Option Nat)} {bs : List Nat}
    (h : sequenceOptions xs = some bs) {b : Nat} (hb : b ∈ bs) :
    some b ∈ xs := by
  induction xs generalizing bs with
  | nil =>
    simp [sequenceOptions] at h
    subst h
    simp at hb
  | cons x rest ih =>
    cases x with
    | none => simp [sequenceOptions] at h
    | some a =>
      simp only [sequenceOptions] at h
      cases hrest : sequenceOptions rest with
      | none => simp [hrest] at h
      | some restBs =>
        simp [hrest] at h
        subst h
        simp only [List.mem_cons] at hb ⊢
        rcases hb with rfl | hb'
        · exact .inl rfl
        · exact .inr (ih hrest hb')

private def withinBitBudget (knownBits? : Option (List Nat)) : Bool :=
  match knownBits? with
  | some bs => bs.sum ≤ maxPerfectHashBits
  | none => false

/-- Select low-NDV `PerfectHashAggregate` execution for `aggNode` in `g` when
    all structural, aggregate-call, and cardinality/bit-width criteria hold. -/
def planPerfectHashAgg (stats : Stats) (g : DAG.Graph) (aggNode : Nat) :
    Option PerfectHashAggDecision :=
  match g[aggNode]? with
  | some (.aggregate grp child) =>
    if !grp.sets.isNone || grp.keys.isEmpty || !grp.calls.all isSupportedAggCall then
      none
    else
      match extractPlainColKeys grp.keys with
      | none => none
      | some groupCols =>
        let tab := DAG.tabulate (DAG.Node.planStats stats) g
        let estGroups := (DAG.read tab aggNode).rows
        let childIdx := aggNode + 1 + child
        let childStats := DAG.read tab childIdx
        let perKeyBits? := groupCols.map (keyRequiredBits? stats g childIdx childStats)
        let knownBits? := sequenceOptions perKeyBits?
        if estGroups ≤ maxPerfectHashGroups || withinBitBudget knownBits? then
          let fallbackBits := bitsForRange (estGroups - 1)
          let requiredBits := match knownBits? with
            | some bs => bs
            | none => perKeyBits?.map (·.getD fallbackBits)
          some { groupCols, estimatedGroups := estGroups, requiredBits }
        else
          none
  | _ => none

/-- Soundness of `planPerfectHashAgg`: any returned decision corresponds to a standard
    non-empty plain-column grouped aggregate with non-distinct, unfiltered calls. -/
theorem planPerfectHashAgg_sound
    (stats : Stats) (g : DAG.Graph) (aggNode : Nat) (d : PerfectHashAggDecision)
    (h : planPerfectHashAgg stats g aggNode = some d) :
    ∃ grp child,
      g[aggNode]? = some (.aggregate grp child) ∧
      grp.sets = none ∧
      grp.keys = d.groupCols.map Expr.col ∧
      d.groupCols ≠ [] ∧
      ∀ c ∈ grp.calls, c.distinct = false ∧ c.filter = .const true := by
  unfold planPerfectHashAgg at h
  cases hnode : g[aggNode]? with
  | none =>
    simp [hnode] at h
  | some n =>
    rw [hnode] at h
    cases n with
    | aggregate grp child =>
      dsimp only at h
      split at h
      · cases h
      · rename_i hguard
        simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hguard
        rcases hguard with ⟨⟨hsetsNotFalse, hkeysNotEmpty⟩, hcallsNotFalse⟩
        have hsets : grp.sets = none := by
          cases hs : grp.sets with
          | none => rfl
          | some _ => simp [hs] at hsetsNotFalse
        have hkeysNeNil : grp.keys ≠ [] := by
          intro hempty
          simp [hempty] at hkeysNotEmpty
        have hcallsAll : grp.calls.all isSupportedAggCall = true := by
          cases hc : grp.calls.all isSupportedAggCall with
          | true => rfl
          | false => exact absurd hc hcallsNotFalse
        cases hcols : extractPlainColKeys grp.keys with
        | none =>
          simp [hcols] at h
        | some groupCols =>
          rw [hcols] at h
          dsimp only at h
          split at h
          · cases h
            have hkeysEq : grp.keys = groupCols.map Expr.col := extractPlainColKeys_sound hcols
            have hcolsNeNil : groupCols ≠ [] := by
              intro hnil
              rw [hnil] at hkeysEq
              exact hkeysNeNil hkeysEq
            refine ⟨grp, child, rfl, hsets, hkeysEq, hcolsNeNil, ?_⟩
            intro c hc
            have hsup : isSupportedAggCall c = true :=
              List.all_eq_true.mp hcallsAll c hc
            unfold isSupportedAggCall at hsup
            simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hsup
            exact ⟨hsup.1.1, hsup.1.2⟩
          · cases h
    | scan _ | values _ _ | tableFunctionScan _ | filter _ _ | project _ _
    | «calc» _ _ _ | join _ _ _ _ | sort _ _ _ _ | window _ _ | union _ _ _
    | intersect _ _ _ | minus _ _ _ | correlate _ _ _ _ _ | exchange _ _
    | sortExchange _ _ _ | uncollect _ _ _ | snapshot _ _ _ _ | repeatUnion _ _ _
    | tableSpool _ | matchRows _ _ | asofJoin _ _ _ | tableModify _ _ _ =>
      simp at h

/-- Every planned decision satisfies either the low-cardinality bound (`≤ 4096`)
    or the packed key bit-width budget (`≤ 18` bits), and has one bit width per key. -/
theorem planPerfectHashAgg_budget
    (stats : Stats) (g : DAG.Graph) (aggNode : Nat) (d : PerfectHashAggDecision)
    (h : planPerfectHashAgg stats g aggNode = some d) :
    d.requiredBits.length = d.groupCols.length ∧
    (d.estimatedGroups ≤ maxPerfectHashGroups ∨ d.requiredBits.sum ≤ maxPerfectHashBits) ∧
    (∀ b ∈ d.requiredBits, 1 ≤ b ∧ b ≤ maxKeyBits) := by
  unfold planPerfectHashAgg at h
  cases hnode : g[aggNode]? with
  | none => simp [hnode] at h
  | some n =>
    rw [hnode] at h
    cases n with
    | aggregate grp child =>
      dsimp only at h
      split at h
      · cases h
      · cases hcols : extractPlainColKeys grp.keys with
        | none => simp [hcols] at h
        | some groupCols =>
          rw [hcols] at h
          dsimp only at h
          generalize hseq : sequenceOptions
            (groupCols.map (keyRequiredBits? stats g (aggNode + 1 + child)
              (DAG.read (DAG.tabulate (DAG.Node.planStats stats) g) (aggNode + 1 + child)))) =
            knownBits?
          rw [hseq] at h
          cases knownBits? with
          | none =>
            dsimp only [withinBitBudget] at h
            split at h
            · rename_i hcond
              cases h
              simp only [Bool.or_false, decide_eq_true_eq] at hcond
              refine ⟨by simp, .inl hcond, ?_⟩
              intro b hb
              simp only [List.mem_map] at hb
              rcases hb with ⟨ob, ⟨k, _, rfl⟩, rfl⟩
              cases hkb : keyRequiredBits? stats g (aggNode + 1 + child)
                  (DAG.read (DAG.tabulate (DAG.Node.planStats stats) g) (aggNode + 1 + child)) k with
              | none =>
                exact ⟨bitsForRange_pos _, bitsForRange_le_max _⟩
              | some kb =>
                exact keyRequiredBits?_bounds hkb
            · cases h
          | some bs =>
            dsimp only [withinBitBudget] at h
            split at h
            · rename_i hcond
              cases h
              simp only [Bool.or_eq_true, decide_eq_true_eq] at hcond
              refine ⟨by simpa using sequenceOptions_length hseq, hcond, ?_⟩
              intro b hb
              have hmem := sequenceOptions_mem hseq hb
              simp only [List.mem_map] at hmem
              rcases hmem with ⟨k, _, hkb⟩
              exact keyRequiredBits?_bounds hkb
            · cases h
    | scan _ | values _ _ | tableFunctionScan _ | filter _ _ | project _ _
    | «calc» _ _ _ | join _ _ _ _ | sort _ _ _ _ | window _ _ | union _ _ _
    | intersect _ _ _ | minus _ _ _ | correlate _ _ _ _ _ | exchange _ _
    | sortExchange _ _ _ | uncollect _ _ _ | snapshot _ _ _ _ | repeatUnion _ _ _
    | tableSpool _ | matchRows _ _ | asofJoin _ _ _ | tableModify _ _ _ =>
      simp at h

end SummonDB.Physical
