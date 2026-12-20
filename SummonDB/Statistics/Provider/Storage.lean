import SummonDB.Statistics.Provider.Filters

namespace SummonDB.Statistics

def widthHistogram (t : Table) (i : Nat) :=
  buildFreqTable ((columnCells t i).map cellBytes)

def orderQuality (t : Table) (i : Nat) : Option ℚ :=
  let xs := columnCells t i
  let cs := (xs.zip xs.tail).filterMap fun p => p.1.compare? p.2
  ratio? (cs.filter (· != .gt)).length cs.length

def StorageSample.compression (s : StorageSample) (i : Nat) : Option ℚ := do
  let t ← s.data
  let bytes ← (← s.encoded)[i]?
  ratio? ((columnCells t i).map cellBytes).sum bytes

def StorageSample.occupancy (s : StorageSample) (rows : Nat) : Option ℚ := do
  let slots ← s.capacity
  guard (rows ≤ slots)
  ratio? rows slots

def StorageSample.conditional (s : StorageSample) (p : Pred) (i : Nat) :=
  s.data.map fun t => collectColumnDistribution (t.filter (test p)) i

def FragmentProfile.leaves : FragmentProfile → List TableProfile
  | .node t children =>
    if complete children t.rowCount t.provenance.epoch then
      (children.map fun child => child.leaves).flatten
    else [t]

structure FragmentRead where
  profile : TableProfile
  details : Option StorageSample
  hits : Nat

def StatsProvider.access (sp : StatsProvider) (name : String) (p : Pred) :
    Option (List FragmentRead) := do
  let parts := sp.fragments name
  guard (!parts.isEmpty)
  let epoch := ((sp.profiles name).map (·.provenance.epoch)).getD 0
  guard (complete parts (sp.rows name) epoch)
  return (parts.flatMap FragmentProfile.leaves).map fun t =>
    let s := (sp.storage name t.name).filter (·.epoch == epoch)
    let hits := (s.bind (·.data)).filter (·.length == t.rowCount)
    ⟨t, s, (hits.map fun xs => (xs.filter (test p)).length).getD
      (localRows sp p (.node t []))⟩

def byLayout (xs : List FragmentRead) :=
  let layout := fun x : FragmentRead => x.details.bind (·.layout)
  (xs.map layout).eraseDups.map fun l => (l, xs.filter fun x => layout x == l)

def domainOverlap (a b : FragmentRead) (i : Nat) :=
  keyOverlap (a.profile.columns i).frequencies (b.profile.columns i).frequencies

def workerLoads (xs : List FragmentRead) : Option (List Nat) := do
  let jobs ← xs.mapM fun x => do
    let s ← x.details
    return (← s.worker, x.profile.rowCount)
  return (jobs.map Prod.fst).eraseDups.map fun w =>
    ((jobs.filter (·.1 == w)).map Prod.snd).sum

def imbalance (loads : List Nat) :=
  ratio? (loads.foldl max 0 * loads.length) loads.sum

/-- Candidate reads are estimates. A zero estimate never authorizes skipping rows. -/
def readCost (xs : List FragmentRead) : ObservedCost :=
  let touched := xs.filter (·.hits > 0)
  let sizes : Option (List Nat) := touched.mapM fun x => do
    let s ← x.details
    return (← s.encoded).sum
  let delay := (workerLoads touched).map fun loads =>
    loads.foldl max 0 - loads.sum / max 1 loads.length
  { readBytes := sizes.map List.sum
    fragments := touched.length
    straggler := delay.getD 0 }

theorem readCost_fragments_le (xs : List FragmentRead) :
    (readCost xs).fragments ≤ xs.length := List.length_filter_le _ _

end SummonDB.Statistics
