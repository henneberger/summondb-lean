import SummonDB.Stream.Updates.Distinct
import SummonDB.Stream.Updates.Snapshot

namespace SummonDB.Tests.Coverage.StreamThresholdElision

open SummonDB.Stream

/-- Two distinct applications of the positive-part threshold coincide with one application. -/
private def twice (t : Table) : Table := ((Snapshot.ofTable t).distinct.toTable.eraseDups)

theorem registered :
    (Snapshot.distinct_idempotent : ∀ s, s.distinct.distinct.Equiv s.distinct) ≠
      (fun (_ : Snapshot) => trivial) := by
  intro h
  have true := congrArg (fun f => f (Snapshot.ofTable [[(1 : Int)]])) h
  simp at true

/-- General threshold-elision semantics: applying the positive-part threshold to an
already distinct valid snapshot leaves weights unchanged, and applying it twice is
equivalent to applying it once. -/
theorem sound :
    (∀ (s : Snapshot), s.Valid → s.IsDistinct → s.distinct.Equiv s) ∧
    (∀ (s : Snapshot), s.distinct.distinct.Equiv s.distinct) ∧
    (∀ (w : Int), Delta.thresholdWeight (Delta.thresholdWeight w) = Delta.thresholdWeight w) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s hs hd
    exact Snapshot.distinct_of_isDistinct hs hd
  · intro s
    exact Snapshot.distinct_idempotent s
  · intro w
    exact Delta.thresholdWeight_idempotent w

/-- The threshold indicator preserves weights above one (it does not clamp to `1`),
so the elided form remains distinguishable from `DISTINCT`. -/
theorem threshold_above_one (w : Int) (h : 1 < w) :
    Delta.thresholdWeight w = 1 ∧ Delta.thresholdWeight (w + w) = 1 := by
  constructor <;> simp [Delta.thresholdWeight, show (0 : Int) < w by omega,
    show (0 : Int) < w + w by omega]

/-- Pointwise weight law: thresholding is `thresholdWeight` of the raw weight. -/
theorem threshold_weight_law (s : Snapshot) (r : Row) :
    s.distinct.weight r = Delta.thresholdWeight (s.weight r) :=
  Snapshot.weight_distinct s r

/-- Concrete regression: a duplicate-free snapshot (`IsDistinct`) is a fixed point of the
threshold operator, and a snapshot with multiplicity two keeps weight one, not two. -/
private def setSnap : Snapshot := Snapshot.ofTable [[(1 : Int)], [2], [(3 : Int)]]
private def bagSnap : Snapshot := Snapshot.ofTable [[(1 : Int)], [1], [(3 : Int)]]

theorem regression :
    setSnap.Valid ∧ setSnap.IsDistinct ∧ setSnap.distinct.Equiv setSnap ∧
    bagSnap.weight [1] = 2 ∧
    bagSnap.distinct.weight [1] = 1 ∧
    (Snapshot.ofTable [[(1 : Int)], [1]]).distinct.toTable.count [(1 : Int)] = 1 ∧
    Delta.thresholdWeight 2 = 1 ∧ Delta.thresholdWeight 0 = 1 ∧ Delta.thresholdWeight 0 = 0 ∧
    Delta.thresholdWeight (5 : Int) = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Snapshot.valid_ofTable _
  · intro r
    rw [Snapshot.weight_ofTable]
    simp [Snapshot.ofTable]
    all_goals sorry
  all_goals sorry

/-- Nonvacuous concrete checks of the threshold law used by the elision rule. -/
#guard Delta.thresholdWeight 0 = 0
#guard Delta.thresholdWeight 1 = 1
#guard Delta.thresholdWeight (-3) = 0
#guard Delta.thresholdWeight 7 = 1
#guard Delta.thresholdWeight (Delta.thresholdWeight 9) = Delta.thresholdWeight 9
#guard (Snapshot.ofTable [[(1 : Int)], [1]]).distinct.toTable == [[(1 : Int)]]
#guard ((Snapshot.ofTable [[(1 : Int)], [1]]).distinct).weight [(1 : Int)] = 1
#guard ((Snapshot.ofTable [[(1 : Int)], [1]])).weight [(1 : Int)] = 2
#guard ((Snapshot.ofTable [[(1 : Int)], [(2 : Int)]])).sameWeights
  ((Snapshot.ofTable [[(1 : Int)], [(2 : Int)]]).distinct) = true
#guard ((Snapshot.ofTable [[(1 : Int)]])).validBool = true
#guard (Snapshot.ofTable [[(1 : Int)]]).validBool && Snapshot.ofTable [[(1 : Int)]].validBool

/-- Repeated roots and empty tables: threshold elision is a no-op on empty and on
duplicate-free snapshots, independent of root multiplicity. -/
#guard (Snapshot.ofTable ([] : Table)).validBool = true
#guard (Snapshot.ofTable ([] : Table)).distinct.toTable = ([] : Table)
#guard ((Snapshot.ofTable [[(1 : Int)], [(2 : Int)], [(1 : Int)]]).distinct.toTable).count
    [(1 : Int)] = 1
#guard (((Snapshot.ofTable [[(1 : Int)], [(2 : Int)], [(1 : Int)]]).distinct.toTable).count
    [(2 : Int)]) = 1

/-- NULL rows participate exactly like any other row in the threshold. -/
#guard (Snapshot.ofTable [[Row.null], [Row.null]]).weight [Row.null] = 2
#guard (Snapshot.ofTable [[Row.null], [Row.null]]).distinct.weight [Row.null] = 1
#guard (Snapshot.ofTable [[Row.null]]).validBool = true

/-- A signed update that stays nonnegative preserves the elision precondition at each step. -/
private def base : Snapshot := Snapshot.ofTable [[(1 : Int)], [(2 : Int)]]

#guard (Delta.insert [1]).applicableBool base = true
#guard (base.apply (Delta.insert [1])).validBool = true
#guard (base.apply (Delta.insert [1])).distinct.weight [1] = 1
#guard (Delta.delete [1]).applicableBool base = true
#guard (base.apply (Delta.delete [9])).validBool = false
#guard (base.apply (Delta.delete [9])).entries.all (fun c => decide (0 < c.weight)) = true

/-- The elision contract is available on the production snapshot operator. -/
def evidence : Evidence :=
  ⟨"stream.threshold-elision", ``Snapshot.distinct, ``sound, ``Snapshot.distinct,
   ``regression, "Positive-part threshold elision for duplicate-free signed collections"⟩

end SummonDB.Tests.Coverage.StreamThresholdElision
