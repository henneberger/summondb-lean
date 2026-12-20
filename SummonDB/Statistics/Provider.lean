import SummonDB.Statistics.Hooks
import SummonDB.Statistics.Collection

namespace SummonDB.Statistics

/-!
# Unified Statistics Provider Compatible with `SummonDB.Stats` (for 05 / 00 / Optimizer)

Composes single-column `TableProfile`s, multi-column `CompositeDistribution`s, `SortedKeyIndex`
dives, epoch-versioned `FeedbackStore`, `SecondaryStatsProvider`, and `SupportRegistry` into
a single `StatsProvider` that projects cleanly to the existing `Stats` record without altering
any downstream signature.
-/

structure StatsProvider where
  base : Stats := { rows := fun _ => 0 }
  profiles : String → Option TableProfile := fun _ => none
  composites : String → List Nat → Option CompositeDistribution := fun _ _ => none
  indexes : String → Nat → Option SortedKeyIndex := fun _ _ => none
  feedback : FeedbackStore := {}
  secondary : SecondaryStatsProvider := {}
  support : SupportRegistry := { hooks := [standardRangeSupport] }
  maxDiveRanges : Nat := 200
  defaultSelectivityBp : Nat := 5000

/-- Construct a `StatsProvider` from a live `DB` snapshot with exact `TableProfile`s for the
given table names. -/
def StatsProvider.ofDB (db : DB) (sources : List String)
    (numBuckets : Nat := 8) (mcvLimit : Nat := 10) (epoch : Nat := 0) : StatsProvider :=
  { base := Stats.collect db
    profiles := fun name =>
      if sources.contains name then
        some (collectTableProfile name (db name) numBuckets mcvLimit epoch)
      else none }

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
      | some q => exact CardInterval.intersect_wf _ _ _
      | none => exact CardInterval.ofBounds_wf _ _ _

private theorem filterIsNullInterval_wf (d : ColumnDistribution) :
    d.filterIsNullInterval.WF := by
  unfold ColumnDistribution.filterIsNullInterval
  split
  · exact CardInterval.exact_wf _
  · exact CardInterval.ofBounds_wf _ _ _

private theorem estimateRangeFromDist_wf (d : ColumnDistribution) (r : NumericRange) :
    (estimateRangeFromDist d r).WF := by
  cases r with
  | gt c => exact CardInterval.intersect_wf _ _ _
  | lt c => exact CardInterval.intersect_wf _ _ _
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
    | .eq (.col c) (.lit v) => (prof.columns c).filterEqInterval v
    | _ =>
      let est := min prof.rowCount (prof.rowCount * sp.defaultSelectivityBp / 10000)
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
      | _ => min total (total * sp.defaultSelectivityBp / 10000)
    CardInterval.ofBounds 0 est total
  | some prof =>
    match p with
    | .const true => CardInterval.exact prof.rowCount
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
        let est := independenceConjEqEstimate (prof.columns c1) (prof.columns c2) v1 v2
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

/-- Project `StatsProvider` to a standard `SummonDB.Stats` record compatible with `Cost`,
`Physical`, and `Optimizer`. When `defaultSource = some src`, predicate selectivities use
`sp.selectivityBp src p` (incorporating histograms, MCVs, extended stats, index dives,
feedback, and support hooks). -/
def StatsProvider.toStats (sp : StatsProvider) (defaultSource : Option String := none) : Stats :=
  let withProfiles : Stats :=
    { rows := fun name =>
        match sp.profiles name with
        | some p => p.rowCount
        | none => sp.base.rows name
      columns := fun name col =>
        match sp.profiles name with
        | some p => (p.columns col).toColumnStats
        | none => sp.base.columns name col
      selectivity := match defaultSource with
        | some src => fun p => sp.selectivityBp src p
        | none => sp.base.selectivity }
  let withSecondary := sp.secondary.applyToStats withProfiles
  match defaultSource with
  | some _ => withSecondary
  | none => sp.support.applyToStats withSecondary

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
    | const b => cases b <;> exact CardInterval.exact_wf _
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

theorem StatsProvider.toStats_kept_le (sp : StatsProvider) (defaultSource : Option String)
    (p : Pred) (n : Nat) :
    (sp.toStats defaultSource).kept p n ≤ n :=
  Stats.kept_le (sp.toStats defaultSource) p n

theorem StatsProvider.toStats_rows_fallback (sp : StatsProvider) (defaultSource : Option String)
    {source : String} (hprof : sp.profiles source = none)
    (hsec : sp.secondary.isUsable source = false) :
    (sp.toStats defaultSource).rows source = sp.base.rows source := by
  unfold StatsProvider.toStats
  cases defaultSource <;>
    simp [SecondaryStatsProvider.applyToStats, SecondaryStatsProvider.effectiveRows,
      SupportRegistry.applyToStats, hprof, hsec]

theorem StatsProvider.filterInterval_exact_conjEq (sp : StatsProvider) (source : String)
    (t : Table) (c1 c2 numBuckets mcvLimit epoch : Nat) (v1 v2 : Cell)
    (hprof : sp.profiles source = some (collectTableProfile source t numBuckets mcvLimit epoch))
    (hcomp : sp.composites source [c1, c2] = some (collectCompositeDistribution t [c1, c2] epoch)) :
    (sp.filterInterval source (.and (.eq (.col c1) (.lit v1)) (.eq (.col c2) (.lit v2)))).Contains
      (t.filter (test (.and (.eq (.col c1) (.lit v1)) (.eq (.col c2) (.lit v2))))).length := by
  apply sp.feedback.applyToInterval_preserves_contains
  unfold StatsProvider.baseFilterInterval
  simp only [hprof, hcomp]
  exact (collectCompositeDistribution_conjEq_sound t c1 c2 epoch v1 v2).2

end SummonDB.Statistics
