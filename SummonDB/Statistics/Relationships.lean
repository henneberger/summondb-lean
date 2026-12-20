import SummonDB.Statistics.Profile
import SummonDB.Statistics.Frequency

namespace SummonDB.Statistics

def ratio? (n d : Nat) : Option ℚ :=
  if d = 0 then none else some ((n : ℚ) / d)

structure JoinSummary where
  commonKeys : Nat
  fanout : List (Nat × Nat)
  coverage : Option ℚ
  unmatchedLeft : Nat
  unmatchedRight : Nat
  pairs : Nat
  selectivity : Option ℚ
  heavyPairs : Nat
  expansion : Option ℚ

def keyOverlap {α : Type} [DecidableEq α] (a b : List (α × Nat)) : Nat :=
  (a.filter fun e => freqLookup b e.1 > 0).length

/-- Each bin of the fanout histogram counts probe rows, including nulls at zero. -/
def joinSummary (l r : Table) (i j : Nat) (heavyBp := 1000) : JoinSummary :=
  let a := collectFreqs l i
  let b := collectFreqs r j
  let hits := freqSemiCount a b
  let pairs := freqInnerProduct a b
  { commonKeys := keyOverlap a b
    fanout := buildFreqTable ((columnCells l i).map (freqLookup b))
    coverage := ratio? hits (freqSum a)
    unmatchedLeft := l.length - hits
    unmatchedRight := r.length - freqSemiCount b a
    pairs
    selectivity := ratio? pairs (l.length * r.length)
    heavyPairs := freqInnerProduct (heavyHitters a heavyBp) (heavyHitters b heavyBp)
    expansion := ratio? pairs (max l.length r.length) }

theorem joinSummary_pairs (l r : Table) (w i j : Nat)
    (hw : ∀ a ∈ l, a.length = w) (hi : i < w) :
    (joinSummary l r i j).pairs =
      (joinRows .inner (.eq (.col i) (.col (w + j))) l r).length :=
  (inner_equijoin_length l r w i j hw hi).symm

def conditionalNDV (t : Table) (p : Pred) (i : Nat) :=
  nonNullNDV (t.filter (test p)) i

def implicationFrequency (t : Table) (p q : Pred) :=
  let a := t.filter (test p)
  ratio? (a.filter (test q)).length a.length

def transformDistribution (t : Table) (f : Row → Cell) :=
  collectColumnDistribution (t.map fun r => [f r]) 0

def expressionDistribution (t : Table) (e : Expr) :=
  transformDistribution t fun r => e.eval r

def rangeCoverage (l r : Table) (i j : Nat) : Option ℚ := do
  let lo ← lowerNum? r j
  let hi ← upperNum? r j
  let vs := numericValues l i
  ratio? (vs.filter fun x => decide (lo ≤ x ∧ x ≤ hi)).length vs.length

structure Dependence where
  predictiveAccuracy : Option ℚ
  informationBits : Option Float
  nullPatterns : List ((Bool × Bool) × Nat)

/-- Nulls form a category. Only the logarithmic report uses floating point. -/
def dependence (t : Table) (i j : Nat) : Dependence :=
  let a := buildFreqTable (columnCells t i)
  let b := buildFreqTable (columnCells t j)
  let joint := buildFreqTable (t.map fun r => (r.atCol i, r.atCol j))
  let hits := (a.map fun x => maxFreq (joint.filter fun p => p.1.1 == x.1)).sum
  let bits := joint.foldl (fun acc p =>
    let den := freqLookup a p.1.1 * freqLookup b p.1.2
    acc + Float.ofNat p.2 / Float.ofNat t.length *
      (Float.ofNat (p.2 * t.length) / Float.ofNat den).log / Float.log 2) (0 : Float)
  { predictiveAccuracy := ratio? hits t.length
    informationBits := if t.isEmpty then none else some bits
    nullPatterns := buildFreqTable (t.map fun r => (r.atCol i == .null, r.atCol j == .null)) }

end SummonDB.Statistics
