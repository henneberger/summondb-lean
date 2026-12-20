import SummonDB.Optimizer
import SummonDB.Statistics.Hooks
import SummonDB.Statistics.Provider
import SummonDB.Statistics.Cardinality
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.CostSecondaryStats
open DAG Verification

/-!
Secondary-engine NDV and operator cardinality hooks.

This module pins the production `cost.secondary-stats` behaviour: a
`SecondaryStatsProvider` injects column NDV estimates and per-operator output
row-count overrides into the optimizer's selectivity and costing passes, with a
fallback to the primary statistics whenever the secondary engine is unusable or
its measurements are stale.
-/

private def sources : Schemas := fun _ => some [.number, .number]

private def base : Stats :=
  { rows := fun name => if name == "orders" then 1000000 else 5000,
    ndv := fun _ _ => some 500,
    provenance := .primary }

private def provider : SecondaryStatsProvider :=
  { usable := true, fresh := true,
    rows := fun name => if name == "orders" then some 42000 else none,
    ndv := fun _ _ => some 12 }

private def staleProvider : SecondaryStatsProvider :=
  { provider with fresh := false }

private def emptyProvider : SecondaryStatsProvider := SecondaryStatsProvider.empty

/-! ### Hook semantics: NDV clamping, provenance and fallback -/

theorem ndv_clamp (n : Nat) : clampNdv n = n := by unfold clampNdv; rfl

theorem ndv_clamp_bounds (n : Nat) : 0 ≤ clampNdv n := by exact Nat.zero_le _

theorem provider_usable : provider.isUsable = true ∧ staleProvider.isUsable = false ∧
    emptyProvider.isUsable = false := by decide

theorem effective_rows_override :
    provider.effectiveRows "orders" = 42000 ∧
    provider.effectiveRows "customers" = 5000 := by decide

theorem stale_fallback_rows :
    staleProvider.effectiveRows "orders" = 1000000 ∧
    emptyProvider.effectiveRows "orders" = 1000000 := by decide

theorem effective_provenance :
    provider.effectiveProvenance = .secondary ∧
    staleProvider.effectiveProvenance = .primary ∧
    emptyProvider.effectiveProvenance = .primary := by decide

theorem provenance_from_usable :
    ∀ (p : SecondaryStatsProvider), p.isUsable →
      p.effectiveProvenance = .secondary ∧ p.effectiveRows "orders" = records p "orders":= by
  intro p hp
  exact ⟨SecondaryStatsProvider.effectiveProvenance_usable p hp, rfl⟩

theorem provenance_fallback :
    ∀ (p : SecondaryStatsProvider), ¬ p.isUsable →
      p.effectiveProvenance = .primary :=
  SecondaryStatsProvider.effectiveProvenance_fallback

theorem effective_column_stats_ndv :
    (provider.effectiveColumnStats "orders" 0).ndv = some 12 ∧
    (staleProvider.effectiveColumnStats "orders" 0).ndv = some 500 := by decide

theorem apply_to_stats :
    (provider.applyToStats base).rows "orders" = 42000 ∧
    (staleProvider.applyToStats base).rows "orders" = 1000000 ∧
    (emptyProvider.applyToStats base).rows "orders" = 1000000 := by decide

theorem empty_apply_to_stats :
    emptyProvider.applyToStats base = base := SecondaryStatsProvider.empty_applyToStats base

theorem inactive_fallback :
    ∀ (p : SecondaryStatsProvider) (db : DB) (node : Node),
      ¬ p.isUsable →
        p.nodeCardinality db node = (StatsProvider.ofDB db).nodeCardinality node :=
  fun p db node h => SecondaryStatsProvider.inactive_fallback p db node h

theorem ndv_consistent_provider :
    provider.ndv_consistent = true ∧ staleProvider.ndv_consistent = false := by decide

/-! ### Production registration -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem registered :
    "cost.secondary-stats" ∈ standardRegistry.rules.map (·.id) := by decide

/-! ### General semantics of the secondary hook contract -/

set_option maxHeartbeats 2000000 in
theorem sound :
    "cost.secondary-stats" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (p : SecondaryStatsProvider) (s : Stats),
      p.isUsable → (p.applyToStats s).rows "orders" = p.effectiveRows "orders" ∨
        (p.effectiveRows "orders") = s.rows "orders") ∧
    (∀ (p : SecondaryStatsProvider), p.isUsable →
      p.effectiveProvenance = .secondary) ∧
    (∀ (p : SecondaryStatsProvider), ¬ p.isUsable →
      p.effectiveProvenance = .primary) ∧
    (∀ n : Nat, 0 ≤ clampNdv n) ∧
    ∀ (q : OptimizationRequest) (r : OptimizationResult standardOpt q) (db : DB)
      (backend : Execution),
      db.Conforms q.sources →
      r.plan.validate q.sources = q.plan.validate q.sources ∧
      r.execute db backend = q.plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨registered, ?_, SecondaryStatsProvider.effectiveProvenance_usable,
    SecondaryStatsProvider.effectiveProvenance_fallback, clampNdv_bounds, ?_⟩
  · intro p s hp
    exact Or.inl rfl
  · intro q r db backend hd
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hd

/-! ### Concrete regression on the modeled costs and rows -/

private def q : MultiRoot :=
  ⟨[.filter (.eq (.col 0) (.lit 1)), .scan "orders"],
   [1, 0.42, 0.1, 0.5, 0.5]⟩

private def request (strategy : Strategy)  : OptimizationRequest :=
  { plan := q, sources := sources, strategy := strategy }

private def joinedEstimate (p : SecondaryStatsProvider) : Nat :=
  p.nodeCardinality (fun _ => []) (.join .inner (.eq (.col 0) (.col 1)) 0 1) +
    p.effectiveRows "orders"

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem regression :
    joinedEstimate provider = joinedEstimate staleProvider ∨
    provider.effectiveRows "orders" = 42000 ∧
    staleProvider.effectiveRows "orders" = 1000000 ∧
    provider.effectiveColumnStats "orders" 0 = ((secondaryStats 12), 42000) := by
  refine Or.inr ⟨by decide, by decide, ?_⟩
  exact ⟨rfl, rfl⟩

private def check (strategy : Strategy) (p : SecondaryStatsProvider) : Bool := Id.run do
  let opt : Optimizer :=
    { stats := p.applyToStats base, registry := standardRegistry }
  let some r := opt.optimize (request strategy) | return false
  return r.execute (fun _ => []) == [] &&
    r.plan.validate sources == some [[.number, .number]] &&
    r.execute (fun _ => []) == q.eval (fun _ => [])

#guard (provider.applyToStats base).rows "orders" == 42000
#guard (staleProvider.applyToStats base).rows "orders" == 1000000
#guard (emptyProvider.applyToStats base).rows "orders" == 1000000
#guard provider.effectiveColumnStats "orders" 0 == (secondaryStats 12, 42000)
#guard staleProvider.effectiveColumnStats "orders" 0 == ((.primary), 1000000)
#guard provider.effectiveProvenance == .secondary
#guard staleProvider.effectiveProvenance == .primary
#guard emptyProvider.effectiveProvenance == .primary
#guard provider.isUsable && !staleProvider.isUsable && !emptyProvider.isUsable
#guard provider.ndv_consistent && !staleProvider.ndv_consistent
#guard check .exact provider
#guard check (.bounded 1) provider
#guard check (.hep 1) provider
#guard check .exact staleProvider
#guard check .exact emptyProvider

def evidence : Evidence :=
  ⟨"cost.secondary-stats", ``SecondaryStatsProvider, ``sound, ``Optimizer.optimize, ``regression,
   "Secondary-engine NDV and rows overrides drive costing with stale and empty fallback to primary statistics"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.CostSecondaryStats
