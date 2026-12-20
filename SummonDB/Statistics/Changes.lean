import SummonDB.Statistics.Relationships

namespace SummonDB.Statistics

/-- Exact signed squared Pearson correlation. Undefined for constant series. -/
def correlation (pairs : List (Int × Int)) : Option ℚ := do
  let n : Int := pairs.length
  let x := (pairs.map Prod.fst).sum
  let y := (pairs.map Prod.snd).sum
  let xy := n * (pairs.map fun p => p.1 * p.2).sum - x*y
  let xx := n * (pairs.map fun p => p.1 * p.1).sum - x*x
  let yy := n * (pairs.map fun p => p.2 * p.2).sum - y*y
  guard (xx * yy > 0)
  return (xy : ℚ) * xy.natAbs / (xx * yy : Int)

def snapshotOverlap {α : Type} [DecidableEq α] (before after : List α) : Nat :=
  let b := buildFreqTable after
  ((buildFreqTable before).map fun p => min p.2 (freqLookup b p.1)).sum

def unchangedRatio (before after : List (String × Nat)) :=
  ratio? (snapshotOverlap before.eraseDups after.eraseDups) after.eraseDups.length

structure TimedKey where
  key : Cell
  event : Nat
  arrival : Nat

def lateness (events : List TimedKey) :=
  buildFreqTable (events.map fun e => e.arrival - e.event)

def lifetimes (events : List TimedKey) :=
  buildFreqTable ((events.map (·.key)).eraseDups.map fun k =>
    let times := (events.filter (·.key == k)).map (·.event)
    times.foldl max 0 - times.foldl min (times.headD 0))

/-- One measurement window. Counts refer to the operator's inputs and outputs. -/
structure Changes where
  duration : Nat
  inserts : Nat := 0
  updates : Nat := 0
  deletes : Nat := 0
  affected : Option Nat := none
  positive : Nat := 0
  negative : Nat := 0
  initialBytes : Nat := 0
  finalBytes : Nat := 0
  buckets : List Int := []
  events : List TimedKey := []

namespace Changes
variable (c : Changes)
def consumed := c.inserts + c.updates + c.deletes
def emitted := c.positive + c.negative
def rates := (ratio? c.inserts c.duration, ratio? c.updates c.duration, ratio? c.deletes c.duration)
def amplification := ratio? c.emitted c.consumed
def selectivity := c.affected.bind fun n => if n ≤ c.consumed then ratio? n c.consumed else none
def retractions := ratio? c.negative c.emitted
def growth : Option ℚ :=
  if c.duration = 0 then none else some (((c.finalBytes : ℚ) - c.initialBytes) / c.duration)
def temporal := correlation (c.buckets.zip c.buckets.tail)
def peak := max c.initialBytes c.finalBytes
def maintenance := (c.affected.getD c.consumed) + c.emitted
end Changes

structure Prediction where
  estimated : Nat
  actual : Nat

def Prediction.error (p : Prediction) : Int := (p.actual : Int) - p.estimated

def errorCorrelation (aligned : List (Prediction × Prediction)) :=
  correlation (aligned.map fun p => (p.1.error, p.2.error))

def errorRadius (history : List Prediction) :=
  history.foldl (fun r p => max r p.error.natAbs) 0

theorem errorRadius_le_step (history : List Prediction) (p : Prediction) :
    p.error.natAbs ≤ errorRadius (history ++ [p]) := by
  simp [errorRadius]

def drift {α : Type} [DecidableEq α] (before after : List α) : Option ℚ :=
  let a := buildFreqTable before
  let b := buildFreqTable after
  let total := ((before ++ after).eraseDups.map fun v =>
    ((↑(freqLookup a v * after.length) : Int) - ↑(freqLookup b v * before.length)).natAbs).sum
  ratio? total (2 * before.length * after.length)

end SummonDB.Statistics
