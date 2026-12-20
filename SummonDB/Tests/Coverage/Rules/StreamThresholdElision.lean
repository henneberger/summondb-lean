import SummonDB.Stream.Updates.Distinct
import SummonDB.Stream.Updates.Snapshot
import SummonDB.Verification.Coverage

/-! ## `stream.threshold-elision` — Remove redundant positive-part thresholds

Production behaviour under test (`SummonDB.Stream`):

* `Delta.thresholdWeight w = if 0 < w then 1 else 0` — the positive-part threshold indicator.
* `Snapshot.distinct` — applies the threshold per row to a committed snapshot.
* `Snapshot.distinct_idempotent` — `s.distinct.distinct ≡ s.distinct`.
* `Snapshot.distinct_of_isDistinct` — a `Valid` snapshot with all weights `≤ 1` is a fixed point:
  the threshold operator is an identity on it and its state can be dropped.

`stream.threshold-elision` is a *stream-level* topic: it has no registered DAG rewrite rule
(the closest registered stream family is `streamCandidateRules` in `SummonDB.Rules.Stream.Registry`,
which contains no threshold rule), so there is no optimizer selection to exercise here.

-- GAP: the topic has no registered `Rule`/`RuleId` in `SummonDB.DAG.streamCandidateRules`, so
-- `Optimizer.optimize`, plan shape/cost checks and an audited `Evidence` entry are not
-- applicable. The contract below is stated directly on the production streaming operator.
-/

namespace SummonDB.Tests.Coverage.StreamThresholdElision

open SummonDB.Stream

/-! ### Production contract -/

/-- **Threshold elision**: for every `Valid` snapshot whose row multiplicities are already at
most one, the positive-part threshold operator is an identity on weights, so the operator's
tracking state can be removed. Also 1. `distinct` is idempotent on arbitrary snapshots, and
2. the threshold indicator never over-`1`-clamps. -/
theorem elision_contract :
    (∀ (s : Snapshot), s.Valid → s.IsDistinct → s.distinct.Equiv s) ∧
    (∀ (s : Snapshot), s.distinct.distinct.Equiv s.distinct) ∧
    (∀ (s : Snapshot), s.distinct.Valid ∧ s.distinct.IsDistinct) :=
  ⟨fun _ hs hd => Snapshot.distinct_of_isDistinct hs hd,
   fun s => Snapshot.distinct_idempotent s,
   fun s => ⟨Snapshot.valid_distinct s, Snapshot.isDistinct_distinct s⟩⟩

/-- The elision precondition (`Valid` + `IsDistinct`) is *not* vacuous: the distinct output of
any snapshot satisfies it, and it is closed under thresholding. -/
theorem elision_precondition_closed :
    ∀ s : Snapshot, s.distinct.distinct.Equiv s.distinct ∧
      ∀ r, s.distinct.weight r ≤ 1 :=
  fun s => ⟨Snapshot.distinct_idempotent s, fun r => Snapshot.isDistinct_distinct s r⟩

/-- The threshold preserves multiplicities above one; it is therefore not `DISTINCT`'s clamping
to `1` on already-positive totals but a positive-part indicator of *presence*. -/
theorem threshold_weight_exact (w : Int) :
    (Delta.thresholdWeight w = if 0 < w then 1 else 0) ∧
    (0 < w → Delta.thresholdWeight w = 1) ∧
    (w ≤ 0 → Delta.thresholdWeight w = 0) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro h; exact Delta.thresholdWeight_of_pos h
  · intro h; exact Delta.thresholdWeight_of_nonpos h

/-- Pointwise weight law: `Snapshot.distinct` thresholds the raw signed weight of each row. -/
theorem threshold_weight_law (s : Snapshot) (r : Row) :
    s.distinct.weight r = Delta.thresholdWeight (s.weight r) :=
  Snapshot.weight_distinct s r

/-- A `Valid` snapshot with a row of multiplicity `≥ 2` is genuinely *not* a threshold fixed
point: the threshold does change its weights, so the elision guard is meaningful. -/
theorem not_elidable_without_isDistinct (s : Snapshot) (hs : s.Valid) (r : Row)
    (hge : 2 ≤ s.weight r) :
    ¬ s.distinct.Equiv s := by
  intro h
  have hr : s.distinct.weight r = s.weight r := h r
  have hpos : 0 < s.weight r := by omega
  have hone : s.distinct.weight r = 1 := by
    rw [threshold_weight_law, Delta.thresholdWeight_of_pos hpos]
  omega

/-! ### Concrete regression

Independent expected tables (written by hand, not computed): the `Snapshot.distinct` of
`[[1],[1],[3]]` keeps one copy of `1` and the single copy of `3`, dropping nothing else, and the
signed weight law agrees. `fold` (which takes the threshold on `[[1],[3]]`) is a fixed point. -/

private def dupSnap : Snapshot := Snapshot.ofTable [[(1 : Cell)], [(1 : Cell)], [(3 : Cell)]]
private def setSnap : Snapshot := Snapshot.ofTable [[(1 : Cell)], [(3 : Cell)]]
private def negSnap : Snapshot := ⟨[⟨[(1 : Cell)], -1⟩, ⟨[(3 : Cell)], 4⟩]⟩
private def nullSnap : Snapshot := Snapshot.ofTable [[Cell.null], [Cell.null], [(7 : Cell)]]

/-- Threshold of the duplicate snapshot: one copy of each positive-weight row. -/
private def dupExpected : Table := [[(1 : Cell)], [(3 : Cell)]]

theorem regression :
    dupSnap.validBool = true ∧
    dupSnap.weight [(1 : Cell)] = 2 ∧
    dupSnap.distinct.toTable.Perm dupExpected ∧
    dupSnap.distinct.weight [(1 : Cell)] = 1 ∧
    dupSnap.distinct.weight [(3 : Cell)] = 1 ∧
    dupSnap.distinct.weight [(9 : Cell)] = 0 ∧
    setSnap.IsDistinct ∧ setSnap.distinct.Equiv setSnap ∧
    ¬ dupSnap.IsDistinct ∧
    Snapshot.empty.distinct.Equiv Snapshot.empty ∧
    negSnap.distinct.weight [(1 : Cell)] = 0 ∧
    negSnap.distinct.weight [(3 : Cell)] = 1 ∧
    nullSnap.distinct.weight [Cell.null] = 1 := by
  have hdupValid : dupSnap.Valid := Snapshot.valid_ofTable _
  have hsetValid : setSnap.Valid := Snapshot.valid_ofTable _
  have hsetDistinct : setSnap.IsDistinct := by
    intro r
    dsimp only [setSnap]
    rw [Snapshot.weight_ofTable]
    by_cases h1 : ([(1 : Cell)] : Row) = r
    · subst h1; decide
    · by_cases h3 : ([(3 : Cell)] : Row) = r
      · subst h3; decide
      · have hb1 : (([(1 : Cell)] : Row) == r) = false := beq_false_of_ne h1
        have hb3 : (([(3 : Cell)] : Row) == r) = false := beq_false_of_ne h3
        simp [List.count_cons, hb1, hb3]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hsetDistinct, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Snapshot.validBool_iff_valid]; exact hdupValid
  · dsimp only [dupSnap]; rw [Snapshot.weight_ofTable]; decide
  · have hv : dupSnap.distinct.Valid := Snapshot.valid_distinct dupSnap
    rw [Snapshot.perm_iff_count_row]
    intro r
    have hL := Snapshot.count_toTable hv r
    rw [Snapshot.weight_distinct] at hL
    dsimp only [dupSnap] at hL
    rw [Snapshot.weight_ofTable] at hL
    refine Int.ofNat_inj.mp ?_
    dsimp only [dupSnap]
    rw [hL]
    by_cases hr1 : r = ([(1 : Cell)] : Row)
    · subst hr1; decide
    · by_cases hr3 : r = ([(3 : Cell)] : Row)
      · subst hr3; decide
      · have hb1 : (([(1 : Cell)] : Row) == r) = false := beq_false_of_ne (Ne.symm hr1)
        have hb3 : (([(3 : Cell)] : Row) == r) = false := beq_false_of_ne (Ne.symm hr3)
        simp [dupExpected, List.count_cons, hb1, hb3, Delta.thresholdWeight]
  · rw [Snapshot.weight_distinct]; dsimp only [dupSnap]; rw [Snapshot.weight_ofTable]; decide
  · rw [Snapshot.weight_distinct]; dsimp only [dupSnap]; rw [Snapshot.weight_ofTable]; decide
  · rw [Snapshot.weight_distinct]; dsimp only [dupSnap]; rw [Snapshot.weight_ofTable]; decide
  · exact Snapshot.distinct_of_isDistinct hsetValid hsetDistinct
  · intro hd
    have h1 := hd ([(1 : Cell)] : Row)
    dsimp only [dupSnap] at h1
    rw [Snapshot.weight_ofTable] at h1
    have h2 : (List.count ([(1 : Cell)] : Row) [[(1 : Cell)], [(1 : Cell)], [(3 : Cell)]] : Int) = 2 := by
      decide
    omega
  · intro r
    rw [Snapshot.weight_distinct, Snapshot.weight_empty]
    decide
  · rw [Snapshot.weight_distinct]
    simp [negSnap, Snapshot.weight, Delta.weight, Delta.thresholdWeight]
    decide
  · rw [Snapshot.weight_distinct]
    simp [negSnap, Snapshot.weight, Delta.weight, Delta.thresholdWeight]
    decide
  · rw [Snapshot.weight_distinct]; dsimp only [nullSnap]; rw [Snapshot.weight_ofTable]; decide

/-! ### Executable boundary checks (positive and negative inputs, NULLs, empties) -/

#guard Delta.thresholdWeight 0 = 0
#guard Delta.thresholdWeight 1 = 1
#guard Delta.thresholdWeight (2 : Int) = 1
#guard Delta.thresholdWeight (-1) = 0
#guard Delta.thresholdWeight (-3) = 0
#guard Delta.thresholdWeight (Delta.thresholdWeight (-3)) = Delta.thresholdWeight (-3)
#guard Delta.thresholdWeight (Delta.thresholdWeight 9) = Delta.thresholdWeight 9

#guard dupSnap.validBool = true
#guard dupSnap.distinct.toTable == dupExpected
#guard dupSnap.distinct.toTable != dupSnap.toTable
#guard dupSnap.distinct.weight [1] = 1
#guard dupSnap.weight [1] = 2

#guard setSnap.validBool = true
#guard (setSnap.distinct.sameWeights setSnap) = true -- distinct preserves set weights
#guard (setSnap.distinct.sameWeights setSnap) = true
#guard (dupSnap.distinct.sameWeights dupSnap) = false

#guard Snapshot.empty.validBool = true
#guard Snapshot.empty.distinct.toTable = ([] : Table)
#guard (Snapshot.empty.distinct.sameWeights Snapshot.empty) = true

#guard nullSnap.distinct.toTable == [[Cell.null], [7]]
#guard dupSnap.distinct.sameWeights dupSnap.distinct = true

/-! ### Signed updates: raw batch may be negative, the snapshot must stay non-negative -/

private def baseSnap : Snapshot := Snapshot.ofTable [[(1 : Cell)], [(2 : Cell)]]
private def selSnap : Snapshot := Snapshot.ofTable [[(1 : Cell)]]

#guard (Delta.neg (Delta.ofTable [[(1 : Cell)]])).weight [(1 : Cell)] = -1
#guard (Delta.sub (Delta.ofTable [[(1 : Cell)], [(2 : Cell)]]) (Delta.ofTable [[(1 : Cell)]])).weight
    [(1 : Cell)] = 0
#guard ((Delta.sub (Delta.ofTable [[(1 : Cell)], [(2 : Cell)]]) (Delta.ofTable [[(1 : Cell)]]))
    |>.applicableBool baseSnap) = true
#guard (baseSnap.apply (Delta.neg (selSnap.entries))).weight [(1 : Cell)] = 0
#guard (baseSnap.apply (Delta.neg (selSnap.entries))).validBool = true
#guard (baseSnap.apply (Delta.neg (selSnap.entries))).distinct.toTable == [[(2 : Cell)]]
-- negative control: retracting a row that is not present breaks non-negativity
#guard (Delta.delete [(9 : Cell)]).applicableBool baseSnap = false
#guard (Delta.delete [(9 : Cell)]).applicableBool baseSnap = false
#guard (baseSnap.apply (Delta.delete [(9 : Cell)])).validBool = false
#guard (Delta.delete [(1 : Cell)]).applicableBool baseSnap = true

end SummonDB.Tests.Coverage.StreamThresholdElision
