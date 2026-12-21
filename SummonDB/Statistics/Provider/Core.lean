import SummonDB.Statistics.Hooks
import SummonDB.Statistics.Changes

namespace SummonDB.Statistics

/-!
# Unified Statistics Provider Compatible with `SummonDB.Stats` (for 05 / 00 / Optimizer)

Composes single-column `TableProfile`s, multi-column `CompositeDistribution`s, `SortedKeyIndex`
dives, epoch-versioned `FeedbackStore`, `SecondaryStatsProvider`, and `SupportRegistry` into
a single `StatsProvider` that projects cleanly to the existing `Stats` record without altering
any downstream signature.
-/

/-- Children describe disjoint parts of the parent's visible snapshot.
    These summaries influence prices only, even when marked exact. -/
inductive FragmentProfile where
  | node (profile : TableProfile) (children : List FragmentProfile)

/-- Physical measurements for a single version of a fragment. -/
structure StorageSample where
  epoch : Nat
  layout : Option String := none
  capacity : Option Nat := none
  encoded : Option (List Nat) := none
  worker : Option String := none
  data : Option Table := none

structure StatsProvider where
  sample : String → Option RowSample := fun _ => none
  sampleLimit : Nat := 128
  pairLimit : Nat := 16384
  storage : String → String → Option StorageSample := fun _ _ => none
  changes : DAG.Node → List PlanStats → Option Changes := fun _ _ => none
  history : DAG.Node → List PlanStats → List Prediction := fun _ _ => []
  uncertainty : String → Option CardBound := fun _ => none
  base : Stats := { rows := fun _ => 0 }
  width : String → Option Nat := fun _ => none
  columnBytes : String → Nat → Option Nat := fun _ _ => none
  fragments : String → List FragmentProfile := fun _ => []
  profiles : String → Option TableProfile := fun _ => none
  composites : String → List Nat → Option CompositeDistribution := fun _ _ => none
  indexes : String → Nat → Option SortedKeyIndex := fun _ _ => none
  feedback : FeedbackStore := {}
  secondary : SecondaryStatsProvider := {}
  support : SupportRegistry := { hooks := [standardRangeSupport] }
  maxDiveRanges : Nat := 200
  defaultSelectivityBp : Nat := 5000

private def atomBytes : Atom → Nat
  | .null | .bool _ => 1
  | .text s => 4 + s.utf8ByteSize
  | .binary b => 4 + b.length
  | _ => 8

def cellBytes : Cell → Nat
  | .scalar x => atomBytes x
  | .array xs => 4 + (xs.map atomBytes).sum
  | .record fields => (fields.map fun f => atomBytes f.2).sum
  | .map entries => 4 + (entries.map fun e => atomBytes e.1 + atomBytes e.2).sum

def meanColumnBytes (t : Table) (i : Nat) : Option Nat :=
  if t.isEmpty then none else
    some (((t.map fun r => cellBytes (r.atCol i)).sum + t.length - 1) / t.length)

def sourceStats (db : DB) : Stats where
  rows name := (db name).length
  columns name col :=
    { distinct := some (nonNullNDV (db name) col)
      lower := lowerNum? (db name) col
      upper := upperNum? (db name) col }

/-- Construct a `StatsProvider` from a live `DB` snapshot with exact `TableProfile`s for the
given table names. -/
def StatsProvider.ofDB (db : DB) (sources : List String)
    (numBuckets : Nat := 8) (mcvLimit : Nat := 10) (epoch : Nat := 0) : StatsProvider :=
  let tables := sources.eraseDups.map fun name =>
    let t := db name
    let width := t.head?.map List.length
    let profile := collectTableProfile name t numBuckets mcvLimit epoch
    let indices := List.range (width.getD 0)
    let columns := indices.map profile.columns
    let sizes := indices.map (meanColumnBytes t)
    (name, (width, sizes, {profile with columns := fun i =>
      match columns[i]? with
      | some d => d
      | none => profile.columns i}))
  { base := sourceStats db
    width := fun name => (tables.lookup name).bind Prod.fst
    columnBytes := fun name col => (tables.lookup name).bind fun t => t.2.1[col]?.join
    profiles := fun name => (tables.lookup name).map (·.2.2) }

/-- Effective row count for `source`: secondary override (if active & fresh), else exact profile,
else `base.rows`. -/
def StatsProvider.rows (sp : StatsProvider) (source : String) : Nat :=
  let primary := match sp.profiles source with
    | some p => p.rowCount
    | none => sp.base.rows source
  if sp.secondary.isUsable source then
    (sp.secondary.rowCountHook source).getD primary
  else primary

private theorem filterEqInterval_wf (d : ColumnDistribution) (v : Cell) :
    (d.filterEqInterval v).WF := by
  unfold ColumnDistribution.filterEqInterval
  split
  · exact CardInterval.exact_wf 0
  · split
    · exact CardInterval.exact_wf _
    · cases v.number? with
      | some q => exact CardInterval.ofBounds_wf _ _ _
      | none => exact CardInterval.ofBounds_wf _ _ _

private theorem filterIsNullInterval_wf (d : ColumnDistribution) :
    d.filterIsNullInterval.WF := by
  unfold ColumnDistribution.filterIsNullInterval
  split
  · exact CardInterval.exact_wf _
  · exact CardInterval.ofBounds_wf _ _ _

private theorem filterGtInterval_wf (d : ColumnDistribution) (c : ℚ) :
    (d.filterGtInterval c).WF := by
  unfold ColumnDistribution.filterGtInterval
  split
  · exact CardInterval.intersect_wf _ _ _
  · exact CardInterval.ofBounds_wf _ _ _

private theorem filterLtInterval_wf (d : ColumnDistribution) (c : ℚ) :
    (d.filterLtInterval c).WF := by
  unfold ColumnDistribution.filterLtInterval
  split
  · exact CardInterval.intersect_wf _ _ _
  · exact CardInterval.ofBounds_wf _ _ _

private theorem estimateRangeFromDist_wf (d : ColumnDistribution) (r : NumericRange) :
    (estimateRangeFromDist d r).WF := by
  cases r with
  | gt c => exact filterGtInterval_wf d c
  | lt c => exact filterLtInterval_wf d c
  | eq c => exact filterEqInterval_wf d (.num c)
  | between lo hi =>
    unfold estimateRangeFromDist
    dsimp only
    by_cases h : hi < lo
    · simp only [h, ↓reduceIte]; exact CardInterval.exact_wf 0
    · simp only [h, ↓reduceIte]; exact CardInterval.ofBounds_wf _ _ _

private theorem conjEqInterval_wf (cd : CompositeDistribution) (v1 v2 : Cell) :
    (cd.conjEqInterval v1 v2).WF := by
  unfold CompositeDistribution.conjEqInterval
  split
  · exact CardInterval.exact_wf 0
  · split
    · exact CardInterval.exact_wf _
    · exact CardInterval.ofBounds_wf _ _ _

private def fallbackRangeOrEq (sp : StatsProvider) (source : String) (prof : TableProfile)
    (p : Pred) : CardInterval :=
  match sp.support.deriveRange? p with
  | some (c, range) =>
    let d := prof.columns c
    match sp.indexes source c with
    | some idx => estimateRangesWithDive (some idx) d [range] sp.maxDiveRanges
    | none => estimateRangeFromDist d range
  | none =>
    match p with
    | .eq (.col c) (.lit v) | .eq (.lit v) (.col c) => (prof.columns c).filterEqInterval v
    | _ =>
      let est :=
        if prof.rowCount = 0 || sp.defaultSelectivityBp = 0 then 0
        else min prof.rowCount (max 1 (prof.rowCount * sp.defaultSelectivityBp / 10000))
      CardInterval.ofBounds 0 est prof.rowCount

private theorem fallbackRangeOrEq_wf (sp : StatsProvider) (source : String) (prof : TableProfile)
    (p : Pred) : (fallbackRangeOrEq sp source prof p).WF := by
  unfold fallbackRangeOrEq
  cases sp.support.deriveRange? p with
  | some cr =>
    rcases cr with ⟨c, range⟩
    dsimp only
    cases sp.indexes source c with
    | some idx => exact estimateRangesWithDive_wf (some idx) (prof.columns c) [range] sp.maxDiveRanges
    | none => exact estimateRangeFromDist_wf (prof.columns c) range
  | none =>
    cases p with
    | eq e1 e2 =>
      cases e1 with
      | col c =>
        cases e2 with
        | lit v => exact filterEqInterval_wf (prof.columns c) v
        | _ => exact CardInterval.ofBounds_wf _ _ _
      | lit v =>
        cases e2 with
        | col c => exact filterEqInterval_wf (prof.columns c) v
        | _ => exact CardInterval.ofBounds_wf _ _ _
      | _ => exact CardInterval.ofBounds_wf _ _ _
    | _ => exact CardInterval.ofBounds_wf _ _ _

/-- Base certified filter interval for predicate `p` on `source` before feedback reconciliation. -/
def StatsProvider.baseFilterInterval (sp : StatsProvider) (source : String) (p : Pred) :
    CardInterval :=
  let total := sp.rows source
  match sp.profiles source with
  | none =>
    let est := match p with
      | .const true => total
      | .const false | .unknown => 0
      | _ =>
        if total = 0 || sp.defaultSelectivityBp = 0 then 0
        else min total (max 1 (total * sp.defaultSelectivityBp / 10000))
    CardInterval.ofBounds 0 est total
  | some prof =>
    match p with
    | .const true =>
      if prof.provenance.isExactFresh then CardInterval.exact prof.rowCount
      else CardInterval.ofBounds 0 prof.rowCount prof.rowCount
    | .const false | .unknown => CardInterval.exact 0
    | .isNull (.col c) => (prof.columns c).filterIsNullInterval
    | .neg (.isNull (.col c)) =>
      let d := prof.columns c
      if d.provenance.isExactFresh then CardInterval.exact d.nonNullCount
      else CardInterval.ofBounds 0 d.nonNullCount d.rowCount
    | .and (.eq (.col c1) (.lit v1)) (.eq (.col c2) (.lit v2)) =>
      match sp.composites source [c1, c2] with
      | some cd => cd.conjEqInterval v1 v2
      | none =>
        let raw := independenceConjEqEstimate (prof.columns c1) (prof.columns c2) v1 v2
        let provenEmpty :=
          prof.rowCount = 0 ||
          ((prof.columns c1).provenance.isExactFresh && ((prof.columns c1).filterEqInterval v1).upper == 0) ||
          ((prof.columns c2).provenance.isExactFresh && ((prof.columns c2).filterEqInterval v2).upper == 0)
        let est := if provenEmpty then raw else min prof.rowCount (max 1 raw)
        CardInterval.ofBounds 0 est prof.rowCount
    | _ => fallbackRangeOrEq sp source prof p

/-- Full filter cardinality interval with fresh feedback reconciliation. -/
def StatsProvider.filterInterval (sp : StatsProvider) (source : String) (p : Pred) : CardInterval :=
  sp.feedback.applyToInterval source p (sp.baseFilterInterval source p)

/-- Selectivity of `p` on `source` in basis points (`0..10000`): checks support functions first,
then converts `filterInterval.estimate` to basis points. -/
def StatsProvider.selectivityBp (sp : StatsProvider) (source : String) (p : Pred) : Nat :=
  match sp.support.selectivityBp? p with
  | some sel => sel
  | none =>
    let total := sp.rows source
    if total = 0 then 0
    else
      let iv := sp.filterInterval source p
      min 10000 ((iv.estimate * 10000) / total)

/-!
## Provider Soundness, Bounds, and Compatibility Theorems
-/

theorem StatsProvider.baseFilterInterval_wf (sp : StatsProvider) (source : String) (p : Pred) :
    (sp.baseFilterInterval source p).WF := by
  unfold StatsProvider.baseFilterInterval
  cases hprof : sp.profiles source with
  | none => exact CardInterval.ofBounds_wf _ _ _
  | some prof =>
    dsimp only
    cases p with
    | const b =>
      cases b
      · exact CardInterval.exact_wf 0
      · dsimp only
        split
        · exact CardInterval.exact_wf _
        · exact CardInterval.ofBounds_wf _ _ _
    | unknown => exact CardInterval.exact_wf 0
    | isNull e =>
      cases e with
      | col c => exact filterIsNullInterval_wf (prof.columns c)
      | _ => exact fallbackRangeOrEq_wf sp source prof _
    | neg q =>
      cases q with
      | isNull e =>
        cases e with
        | col c =>
          dsimp only
          split
          · exact CardInterval.exact_wf _
          · exact CardInterval.ofBounds_wf _ _ _
        | _ => exact fallbackRangeOrEq_wf sp source prof _
      | _ => exact fallbackRangeOrEq_wf sp source prof _
    | and p1 p2 =>
      cases p1 with
      | eq e1 e2 =>
        cases e1 with
        | col c1 =>
          cases e2 with
          | lit v1 =>
            cases p2 with
            | eq e3 e4 =>
              cases e3 with
              | col c2 =>
                cases e4 with
                | lit v2 =>
                  dsimp only
                  cases sp.composites source [c1, c2] with
                  | some cd => exact conjEqInterval_wf cd v1 v2
                  | none => exact CardInterval.ofBounds_wf _ _ _
                | _ => exact fallbackRangeOrEq_wf sp source prof _
              | _ => exact fallbackRangeOrEq_wf sp source prof _
            | _ => exact fallbackRangeOrEq_wf sp source prof _
          | _ => exact fallbackRangeOrEq_wf sp source prof _
        | _ => exact fallbackRangeOrEq_wf sp source prof _
      | _ => exact fallbackRangeOrEq_wf sp source prof _
    | _ => exact fallbackRangeOrEq_wf sp source prof _

theorem StatsProvider.filterInterval_wf (sp : StatsProvider) (source : String) (p : Pred) :
    (sp.filterInterval source p).WF :=
  sp.feedback.applyToInterval_wf source p (sp.baseFilterInterval_wf source p)

theorem StatsProvider.selectivityBp_le (sp : StatsProvider) (source : String) (p : Pred) :
    sp.selectivityBp source p ≤ 10000 := by
  unfold StatsProvider.selectivityBp
  cases h : sp.support.selectivityBp? p with
  | some sel => exact sp.support.selectivityBp_le p h
  | none =>
    dsimp only
    split
    · exact Nat.zero_le _
    · exact Nat.min_le_left _ _

end SummonDB.Statistics
