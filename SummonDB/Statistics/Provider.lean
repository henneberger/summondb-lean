import SummonDB.Statistics.Collection

namespace SummonDB.Statistics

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
  let base := match defaultSource with
    | some _ => withSecondary
    | none => sp.support.applyToStats withSecondary
  {base with refine := some (sp.planStep base)}

instance : Coe StatsProvider Stats := ⟨fun sp => sp.toStats⟩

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

/-!
## Provenance, Alias Propagation, and Unified Node Cardinality Integration
-/

/-- Effective provenance for `source`, preserving secondary provenance when active & fresh,
else primary profile provenance, else synthetic/stale fallback. -/
def StatsProvider.effectiveProvenance (sp : StatsProvider) (source : String) : StatProvenance :=
  let primary := match sp.profiles source with
    | some p => p.provenance
    | none => { method := .synthetic, epoch := 0, stale := true }
  sp.secondary.effectiveProvenance source primary

/-- Build a `TableSummary` for `source` from `StatsProvider`, falling back to `unknownFallback`
when statistics are missing. -/
def StatsProvider.tableSummary (sp : StatsProvider) (source : String) (width : Nat) : TableSummary :=
  match sp.profiles source with
  | some prof =>
    let ts := TableSummary.ofProfile prof width
    if sp.secondary.isUsable source then
      let rows := sp.rows source
      { rowCount := rows, columns := ts.columns.map (·.scaleTo rows) }
    else ts
  | none =>
    let rows := sp.rows source
    { rowCount := rows, columns := List.replicate width (ColumnSummary.unknownFallback rows) }

/-- Trace `TableSummary` across an entire `DAG.Graph` (scan -> project -> filter -> calc -> sort). -/
def StatsProvider.traceSummaries (sp : StatsProvider) (widthOf : String → Nat)
    (g : DAG.Graph) : List TableSummary :=
  DAG.tabulate (nodeTableSummary (fun name => sp.tableSummary name (widthOf name))
    (fun _ _ => none) sp.defaultSelectivityBp) g

/-- Unified per-operator cardinality estimate connecting secondary operator hooks, support-function
table-function hooks, and `DAG.Node.cardinality (sp.toStats defaultSource)`. -/
def StatsProvider.nodeCardinality (sp : StatsProvider) (defaultSource : Option String)
    (rows : Nat → Nat) (n : DAG.Node) : Nat :=
  let s := sp.toStats defaultSource
  sp.predicted s (fun i => {rows := rows i}) n (n.cardinality s rows)

theorem StatsProvider.nodeCardinality_tableFunctionScan (sp : StatsProvider)
    (defaultSource : Option String) (rows : Nat → Nat) (f : TableFunction)
    (hsec : sp.secondary.operatorCardHook (.tableFunctionScan f) rows = none) :
    sp.nodeCardinality defaultSource rows (.tableFunctionScan f) = sp.support.tableFunctionRows f := by
  unfold StatsProvider.nodeCardinality StatsProvider.predicted
  change (match sp.secondary.operatorCardHook (.tableFunctionScan f) rows with
    | some c => c
    | none => sp.support.tableFunctionRows f) = _
  rw [hsec]

/-- Feedback reconciliation never alters certified `lower` or `upper` bounds of `baseFilterInterval`. -/
theorem StatsProvider.filterInterval_bounds_invariant (sp : StatsProvider)
    (source : String) (p : Pred) :
    (sp.filterInterval source p).lower = (sp.baseFilterInterval source p).lower ∧
    (sp.filterInterval source p).upper = (sp.baseFilterInterval source p).upper :=
  sp.feedback.applyToInterval_bounds_invariant source p (sp.baseFilterInterval_wf source p)

/-- Stale feedback (all entries mismatched in epoch) leaves `filterInterval` identical to `baseFilterInterval`. -/
theorem StatsProvider.filterInterval_stale_feedback_ignored (sp : StatsProvider)
    (source : String) (p : Pred)
    (hstale : ∀ e ∈ sp.feedback.entries, e.key = ⟨source, p⟩ →
      e.sourceEpoch ≠ sp.feedback.sourceEpochs source) :
    sp.filterInterval source p = sp.baseFilterInterval source p := by
  unfold StatsProvider.filterInterval FeedbackStore.applyToInterval
  rw [sp.feedback.lookup_rejects_stale_epoch source p hstale]

end SummonDB.Statistics
