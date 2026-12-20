import SummonDB.Statistics.IndexDive
import SummonDB.Statistics.Cardinality

namespace SummonDB.Statistics

/-!
# Secondary-Engine Statistics Hooks (`cost.secondary-stats`) and Planner Support Functions (`cost.support-functions`)

- `SecondaryStatsProvider`: pluggable NDV, row-count, and operator-cardinality overrides gated by
  per-source `active` and `fresh` flags, with strict consistency clamping (`1 ≤ NDV ≤ rows` when
  `rows > 0`, `0` when `rows = 0`) and clean fallback to primary `Stats`.
- `SupportFunction` / `SupportRegistry`: extensible per-predicate selectivity hooks (clamped to
  `0..10000` basis points), table-function row-count hooks, and index-condition range derivation
  hooks with deterministic fallback.
-/

/-!
## Secondary-Engine NDV and Operator Cardinality Hooks (`cost.secondary-stats`)
-/

structure SecondaryStatsProvider where
  active : String → Bool := fun _ => false
  fresh : String → Bool := fun _ => false
  provenance : String → StatProvenance := fun _ => { method := .synthetic, epoch := 0, stale := true }
  rowCountHook : String → Option Nat := fun _ => none
  ndvHook : String → Nat → Option Nat := fun _ _ => none
  operatorCardHook : DAG.Node → (Nat → Nat) → Option Nat := fun _ _ => none

def SecondaryStatsProvider.empty : SecondaryStatsProvider := {}

def SecondaryStatsProvider.isUsable (sp : SecondaryStatsProvider) (source : String) : Bool :=
  sp.active source && sp.fresh source

/-- Effective provenance for `source`: secondary provenance when active & fresh, else primary. -/
def SecondaryStatsProvider.effectiveProvenance (sp : SecondaryStatsProvider)
    (source : String) (primary : StatProvenance) : StatProvenance :=
  if sp.isUsable source then sp.provenance source else primary

theorem SecondaryStatsProvider.effectiveProvenance_usable (sp : SecondaryStatsProvider)
    {source : String} (hu : sp.isUsable source = true) (primary : StatProvenance) :
    sp.effectiveProvenance source primary = sp.provenance source := by
  simp [SecondaryStatsProvider.effectiveProvenance, hu]

theorem SecondaryStatsProvider.effectiveProvenance_fallback (sp : SecondaryStatsProvider)
    {source : String} (h : sp.isUsable source = false) (primary : StatProvenance) :
    sp.effectiveProvenance source primary = primary := by
  simp [SecondaryStatsProvider.effectiveProvenance, h]

def SecondaryStatsProvider.effectiveRows (sp : SecondaryStatsProvider) (base : Stats)
    (source : String) : Nat :=
  if sp.isUsable source then (sp.rowCountHook source).getD (base.rows source)
  else base.rows source

/-- Clamp a secondary-engine NDV override into `[1, rows]` when `rows > 0` and `0` when `rows = 0`. -/
def clampNdv (rows ndv : Nat) : Nat :=
  if rows = 0 then 0 else max 1 (min rows ndv)

theorem clampNdv_bounds (rows ndv : Nat) :
    clampNdv rows ndv ≤ rows ∧
    (rows = 0 → clampNdv rows ndv = 0) ∧
    (0 < rows → 1 ≤ clampNdv rows ndv) := by
  unfold clampNdv
  by_cases h0 : rows = 0
  · subst h0; simp
  · simp only [h0, ↓reduceIte]
    have hpos : 1 ≤ rows := Nat.pos_of_ne_zero h0
    refine ⟨Nat.max_le.mpr ⟨hpos, Nat.min_le_left _ _⟩, ?_, ?_⟩
    · intro hc; exact hc.elim
    · intro _; exact Nat.le_max_left _ _

def SecondaryStatsProvider.effectiveColumnStats (sp : SecondaryStatsProvider) (base : Stats)
    (source : String) (col : Nat) : ColumnStats :=
  let baseCol := base.columns source col
  if sp.isUsable source then
    match sp.ndvHook source col with
    | some n => { baseCol with distinct := some (clampNdv (sp.effectiveRows base source) n) }
    | none => baseCol
  else baseCol

/-- Adapt a `SecondaryStatsProvider` onto an existing `Stats` record, overriding only active,
fresh sources and clamping NDV to consistent table-level bounds. -/
def SecondaryStatsProvider.applyToStats (sp : SecondaryStatsProvider) (base : Stats) : Stats :=
  { base with
    rows := sp.effectiveRows base
    columns := sp.effectiveColumnStats base }

/-- Per-operator cardinality hook with clean fallback to `DAG.Node.cardinality`. -/
def SecondaryStatsProvider.nodeCardinality (sp : SecondaryStatsProvider) (base : Stats)
    (rows : Nat → Nat) (n : DAG.Node) : Nat :=
  (sp.operatorCardHook n rows).getD (n.cardinality (sp.applyToStats base) rows)

theorem SecondaryStatsProvider.inactive_fallback (sp : SecondaryStatsProvider) (base : Stats)
    {source : String} (h : sp.isUsable source = false) (col : Nat) :
    (sp.applyToStats base).rows source = base.rows source ∧
    (sp.applyToStats base).columns source col = base.columns source col := by
  simp [SecondaryStatsProvider.applyToStats, SecondaryStatsProvider.effectiveRows,
    SecondaryStatsProvider.effectiveColumnStats, h]

theorem SecondaryStatsProvider.ndv_consistent (sp : SecondaryStatsProvider) (base : Stats)
    {source : String} (hu : sp.isUsable source = true) {col n : Nat}
    (hhook : sp.ndvHook source col = some n) :
    ∃ d, ((sp.applyToStats base).columns source col).distinct = some d ∧
      d ≤ (sp.applyToStats base).rows source ∧
      ((sp.applyToStats base).rows source = 0 → d = 0) ∧
      (0 < (sp.applyToStats base).rows source → 1 ≤ d) := by
  refine ⟨clampNdv (sp.effectiveRows base source) n, ?_, ?_⟩
  · simp [SecondaryStatsProvider.applyToStats, SecondaryStatsProvider.effectiveColumnStats,
      hu, hhook]
  · exact clampNdv_bounds (sp.effectiveRows base source) n

theorem SecondaryStatsProvider.empty_applyToStats (base : Stats) (source : String) (col : Nat)
    (p : Pred) :
    (SecondaryStatsProvider.empty.applyToStats base).rows source = base.rows source ∧
    (SecondaryStatsProvider.empty.applyToStats base).columns source col = base.columns source col ∧
    (SecondaryStatsProvider.empty.applyToStats base).selectivity p = base.selectivity p := by
  simp [SecondaryStatsProvider.empty, SecondaryStatsProvider.applyToStats,
    SecondaryStatsProvider.effectiveRows, SecondaryStatsProvider.effectiveColumnStats,
    SecondaryStatsProvider.isUsable]

/-!
## Planner Support Functions (`cost.support-functions`)
-/

structure SupportFunction where
  name : String
  /-- Optional selectivity override in basis points (`0..10000`, clamped on dispatch). -/
  selectivityBp? : Pred → Option Nat := fun _ => none
  /-- Optional row-count override for a `TableFunction` scan. -/
  tableFunctionRows? : TableFunction → Option Nat := fun _ => none
  /-- Optional index-condition derivation mapping a predicate to `(col, NumericRange)`. -/
  deriveRange? : Pred → Option (Nat × NumericRange) := fun _ => none

structure SupportRegistry where
  hooks : List SupportFunction := []

def SupportRegistry.empty : SupportRegistry := {}

def SupportRegistry.register (reg : SupportRegistry) (fn : SupportFunction) : SupportRegistry :=
  { hooks := fn :: reg.hooks }

def SupportRegistry.selectivityBp? (reg : SupportRegistry) (p : Pred) : Option Nat :=
  (reg.hooks.findSome? fun h => h.selectivityBp? p).map (min 10000)

def SupportRegistry.tableFunctionRows (reg : SupportRegistry) (f : TableFunction) : Nat :=
  (reg.hooks.findSome? fun h => h.tableFunctionRows? f).getD f.size

def SupportRegistry.deriveRange? (reg : SupportRegistry) (p : Pred) : Option (Nat × NumericRange) :=
  reg.hooks.findSome? fun h => h.deriveRange? p

/-- Apply support-function selectivity hooks onto an existing `Stats` record, falling back
to `base.selectivity` whenever no hook matches. -/
def SupportRegistry.applyToStats (reg : SupportRegistry) (base : Stats) : Stats :=
  { base with
    selectivity := fun p => (reg.selectivityBp? p).getD (base.selectivity p) }

theorem SupportRegistry.selectivityBp_le (reg : SupportRegistry) (p : Pred) {sel : Nat}
    (h : reg.selectivityBp? p = some sel) : sel ≤ 10000 := by
  unfold SupportRegistry.selectivityBp? at h
  cases hfind : reg.hooks.findSome? (fun h => h.selectivityBp? p) with
  | none => simp [hfind] at h
  | some raw =>
    rw [hfind] at h
    injection h with h
    rw [← h]
    exact Nat.min_le_left _ _

theorem SupportRegistry.applyToStats_kept_le (reg : SupportRegistry) (base : Stats)
    (p : Pred) (n : Nat) :
    (reg.applyToStats base).kept p n ≤ n :=
  Stats.kept_le (reg.applyToStats base) p n

theorem SupportRegistry.empty_applyToStats (base : Stats) (p : Pred) :
    (SupportRegistry.empty.applyToStats base).selectivity p = base.selectivity p := by
  simp [SupportRegistry.empty, SupportRegistry.applyToStats, SupportRegistry.selectivityBp?]

theorem SupportRegistry.unmatched_fallback (reg : SupportRegistry) (base : Stats) (p : Pred)
    (hnone : reg.selectivityBp? p = none) :
    (reg.applyToStats base).selectivity p = base.selectivity p := by
  simp [SupportRegistry.applyToStats, hnone]

/-- Built-in range-derivation support function for standard numeric comparisons (`=`, `>`, `<`,
and closed `between` conjunctions `NOT (lo > col) AND NOT (col > hi)`). -/
def standardRangeSupport : SupportFunction where
  name := "standard.numeric-range"
  deriveRange?
    | .eq (.col c) (.lit (.scalar (.num q))) => some (c, .eq q)
    | .eq (.lit (.scalar (.num q))) (.col c) => some (c, .eq q)
    | .gt (.col c) (.lit (.scalar (.num q))) => some (c, .gt q)
    | .gt (.lit (.scalar (.num q))) (.col c) => some (c, .lt q)
    | .and (.neg (.gt (.lit (.scalar (.num lo))) (.col c)))
           (.neg (.gt (.col c') (.lit (.scalar (.num hi))))) =>
        if c == c' then some (c, .between lo hi) else none
    | _ => none

end SummonDB.Statistics
