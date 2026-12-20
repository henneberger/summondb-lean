import SummonDB.Optimizer
import SummonDB.Statistics.Hooks
import SummonDB.Statistics.Provider
import SummonDB.Statistics.Cardinality
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.CostSecondaryStats
open DAG Verification Statistics

/-!
Secondary-engine NDV and operator cardinality hooks (`cost.secondary-stats`).

This module pins the production `cost.secondary-stats` behaviour: a
`SecondaryStatsProvider` injects column NDV estimates and per-operator output
row-count overrides into the optimizer's selectivity and costing passes, with a
fallback to the primary statistics whenever the secondary engine is unusable or
its measurements are stale.
-/

private def base : Stats :=
  { rows := fun name => if name == "orders" then 1000000 else 5000,
    columns := fun _ _ => { distinct := some 500 } }

private def primaryProv : StatProvenance :=
  { method := .exact, epoch := 1, stale := false }

private def secondaryProv : StatProvenance :=
  { method := .synthetic, epoch := 2, stale := false }

private def provider : SecondaryStatsProvider :=
  { active := fun name => name == "orders",
    fresh := fun name => name == "orders",
    provenance := fun _ => secondaryProv,
    rowCountHook := fun name => if name == "orders" then some 42000 else none,
    ndvHook := fun name _ => if name == "orders" then some 12 else none }

private def staleProvider : SecondaryStatsProvider :=
  { provider with fresh := fun _ => false }

private def emptyProvider : SecondaryStatsProvider := SecondaryStatsProvider.empty

/-! ### Hook semantics: NDV clamping, provenance and fallback -/

theorem ndv_clamp_zero (ndv : Nat) : clampNdv 0 ndv = 0 := by
  simp [clampNdv]

theorem ndv_clamp_bounds_test (rows ndv : Nat) :
    clampNdv rows ndv ≤ rows ∧
    (rows = 0 → clampNdv rows ndv = 0) ∧
    (0 < rows → 1 ≤ clampNdv rows ndv) :=
  clampNdv_bounds rows ndv

theorem provider_usable :
    provider.isUsable "orders" = true ∧
    provider.isUsable "customers" = false ∧
    staleProvider.isUsable "orders" = false ∧
    emptyProvider.isUsable "orders" = false := by
  decide

theorem effective_rows_override :
    provider.effectiveRows base "orders" = 42000 ∧
    provider.effectiveRows base "customers" = 5000 := by
  decide

theorem stale_fallback_rows :
    staleProvider.effectiveRows base "orders" = 1000000 ∧
    emptyProvider.effectiveRows base "orders" = 1000000 := by
  decide

theorem effective_provenance_test :
    provider.effectiveProvenance "orders" primaryProv = secondaryProv ∧
    staleProvider.effectiveProvenance "orders" primaryProv = primaryProv ∧
    emptyProvider.effectiveProvenance "orders" primaryProv = primaryProv := by
  decide

theorem provenance_from_usable (sp : SecondaryStatsProvider) {source : String}
    (hu : sp.isUsable source = true) (primary : StatProvenance) :
    sp.effectiveProvenance source primary = sp.provenance source :=
  SecondaryStatsProvider.effectiveProvenance_usable sp hu primary

theorem provenance_fallback_test (sp : SecondaryStatsProvider) {source : String}
    (h : sp.isUsable source = false) (primary : StatProvenance) :
    sp.effectiveProvenance source primary = primary :=
  SecondaryStatsProvider.effectiveProvenance_fallback sp h primary

theorem effective_column_stats_ndv :
    (provider.effectiveColumnStats base "orders" 0).distinct = some 12 ∧
    (staleProvider.effectiveColumnStats base "orders" 0).distinct = some 500 := by
  decide

theorem apply_to_stats :
    (provider.applyToStats base).rows "orders" = 42000 ∧
    (staleProvider.applyToStats base).rows "orders" = 1000000 ∧
    (emptyProvider.applyToStats base).rows "orders" = 1000000 := by
  decide

theorem empty_apply_to_stats (source : String) (col : Nat) (p : Pred) :
    (emptyProvider.applyToStats base).rows source = base.rows source ∧
    (emptyProvider.applyToStats base).columns source col = base.columns source col ∧
    (emptyProvider.applyToStats base).selectivity p = base.selectivity p :=
  SecondaryStatsProvider.empty_applyToStats base source col p

theorem inactive_fallback_test (sp : SecondaryStatsProvider) {source : String}
    (h : sp.isUsable source = false) (col : Nat) :
    (sp.applyToStats base).rows source = base.rows source ∧
    (sp.applyToStats base).columns source col = base.columns source col :=
  SecondaryStatsProvider.inactive_fallback sp base h col

theorem ndv_consistent_provider :
    ∃ d, ((provider.applyToStats base).columns "orders" 0).distinct = some d ∧
      d ≤ (provider.applyToStats base).rows "orders" ∧
      ((provider.applyToStats base).rows "orders" = 0 → d = 0) ∧
      (0 < (provider.applyToStats base).rows "orders" → 1 ≤ d) :=
  SecondaryStatsProvider.ndv_consistent provider base (source := "orders") (col := 0) (n := 12)
    (by decide) (by rfl)

/-! ### General semantics of the secondary hook contract -/

theorem sound :
    (∀ (sp : SecondaryStatsProvider) (s : Stats) (source : String),
      sp.isUsable source = true →
      (sp.applyToStats s).rows source = (sp.rowCountHook source).getD (s.rows source)) ∧
    (∀ (sp : SecondaryStatsProvider) (source : String) (primary : StatProvenance),
      sp.isUsable source = true →
      sp.effectiveProvenance source primary = sp.provenance source) ∧
    (∀ (sp : SecondaryStatsProvider) (source : String) (primary : StatProvenance),
      sp.isUsable source = false →
      sp.effectiveProvenance source primary = primary) ∧
    (∀ rows ndv : Nat, clampNdv rows ndv ≤ rows) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro sp s source hu
    simp [SecondaryStatsProvider.applyToStats, SecondaryStatsProvider.effectiveRows, hu]
  · intro sp source primary hu
    exact SecondaryStatsProvider.effectiveProvenance_usable sp hu primary
  · intro sp source primary h
    exact SecondaryStatsProvider.effectiveProvenance_fallback sp h primary
  · intro rows ndv
    exact (clampNdv_bounds rows ndv).1

/-! ### Concrete regression on modeled costs and rows -/

theorem regression :
    provider.effectiveRows base "orders" = 42000 ∧
    staleProvider.effectiveRows base "orders" = 1000000 ∧
    (provider.effectiveColumnStats base "orders" 0).distinct = some 12 ∧
    (staleProvider.effectiveColumnStats base "orders" 0).distinct = some 500 := by
  decide

#guard (provider.applyToStats base).rows "orders" == 42000
#guard (staleProvider.applyToStats base).rows "orders" == 1000000
#guard (emptyProvider.applyToStats base).rows "orders" == 1000000
#guard (provider.effectiveColumnStats base "orders" 0).distinct == some 12
#guard (staleProvider.effectiveColumnStats base "orders" 0).distinct == some 500
#guard provider.effectiveProvenance "orders" primaryProv == secondaryProv
#guard staleProvider.effectiveProvenance "orders" primaryProv == primaryProv
#guard emptyProvider.effectiveProvenance "orders" primaryProv == primaryProv
#guard provider.isUsable "orders" && !staleProvider.isUsable "orders" && !emptyProvider.isUsable "orders"

private def checkE2E (strategy : Strategy) (prov : SecondaryStatsProvider) (expectRows : Nat) : Bool := Id.run do
  let m : DAG.MultiRoot := ⟨[.scan "orders"], [0, 0]⟩
  let opt : Optimizer :=
    { stats := prov.applyToStats base, registry := (Registry.create []).get (by decide) }
  let req : OptimizationRequest :=
    { plan := m, sources := fun _ => some [.number], strategy }
  let some r := opt.optimize req | return false
  let d : DB := fun _ => [[1], [2], [.null], [2]]
  return opt.stats.rows "orders" == expectRows &&
    r.execute d == [d "orders", d "orders"] &&
    r.plan.validate req.sources == m.validate req.sources &&
    r.cost <= opt.objective m

#guard checkE2E .exact provider 42000
#guard checkE2E (.bounded 1) provider 42000
#guard checkE2E (.hep 1) provider 42000
#guard checkE2E .exact staleProvider 1000000
#guard checkE2E .exact emptyProvider 1000000

def evidence : Evidence :=
  ⟨"cost.secondary-stats", ``SecondaryStatsProvider.effectiveRows, ``sound, ``Optimizer.optimize,
   ``regression,
   "Secondary-engine NDV and rows overrides drive Optimizer.optimize costing and execute with stale and empty fallback to primary statistics"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.CostSecondaryStats
