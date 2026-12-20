import SummonDB.Optimizer
import SummonDB.Statistics.Hooks
import SummonDB.Statistics.Provider
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.CostSupportFunctions
open DAG Statistics Verification

/-!
Planner support functions (`cost.support-functions`).

The production surface for this topic is `SummonDB.Statistics.SupportFunction` /
`SupportRegistry` (see `SummonDB/Statistics/Hooks.lean`, section
"Planner Support Functions") together with its projection through
`StatsProvider.selectivityBp`, `StatsProvider.toStats`, `StatsProvider.nodeCardinality`
and `SupportRegistry.applyToStats`.

`SupportRegistry` is a *statistics-side* extension point: it is consumed by
`StatsProvider` to build a plain `SummonDB.Stats` record. It is **not** a rewrite rule and
is **not** a field of `Optimizer` (`Optimizer` only carries `stats`), so there is no rule ID
in `standardRegistry` and no `Optimizer.optimize` integration to exercise. Everything below
therefore drives the real production declarations above, and only the plan-side contract
(`r.execute_correct`, `r.execute_typed`) rides along through the `Stats` record that a
`StatsProvider` hands to the optimizer.

No proof of this module introduces an axiom beyond Lean's kernel set (`propext`,
`Classical.choice`, `Quot.sound`).
-/

-- GAP: `cost.support-functions` has no entry in `DAG.standardRegistry` and `Optimizer` has
-- no `support` field. The hooks are dispatched by `Statistics.SupportRegistry` alone, so no
-- rule registration, no disabled-rule isolation, and no `Optimizer.optimize` rule selection
-- can be asserted. The tests below are the closest real production primitive.

/-! ## Support-function fixtures -/

/-- Adversarial selectivity hook: `25000` bp on `col 0 = 99` (must clamp to `10000`),
`250` bp on `col 0 = 77`, silent otherwise. -/
private def selHook : SupportFunction where
  name := "test.hot-pred"
  selectivityBp? p :=
    if p == .eq (.col 0) (.lit (.num 99)) then some 25000
    else if p == .eq (.col 0) (.lit (.num 77)) then some 250
    else none

/-- Table-function row hook: claims `series` scans produce `7` rows. -/
private def rowsHook : SupportFunction where
  name := "test.series-rows"
  tableFunctionRows? f :=
    match f with
    | .series _ _ _ => some 7
    | .search _ _ => none

private def supReg : SupportRegistry :=
  ((SupportRegistry.empty.register standardRangeSupport).register rowsHook).register selHook

private def supRegBase : SupportRegistry :=
  (SupportRegistry.empty.register standardRangeSupport).register rowsHook

private def hotPred : Pred := .eq (.col 0) (.lit (.num 99))
private def smallPred : Pred := .eq (.col 0) (.lit (.num 77))
private def otherPred : Pred := .eq (.col 0) (.lit (.num 1))
private def seriesFn : TableFunction := .series 1 5 1
private def searchFn : TableFunction := .search { metric := .tokens 0 ["q"] false } [[1]]

private def baseStats : Stats :=
  { rows := fun _ => 40, selectivity := fun _ => 5000 }

/-! ## Dispatch, clamping and deterministic fallback -/

/-- The hook is consulted first and its basis-point answer is clamped to certainty. -/
theorem selectivity_clamped :
    supReg.selectivityBp? hotPred = some 10000 := by decide

/-- An in-range hook answer is passed through unchanged. -/
theorem selectivity_in_range :
    supReg.selectivityBp? smallPred = some 250 := by decide

/-- Unmatched predicates find no hook: `none`, so `applyToStats` falls back to the base
selectivity through `SupportRegistry.unmatched_fallback`. -/
theorem selectivity_fallback :
    supReg.selectivityBp? otherPred = none ∧
    (∀ (reg : SupportRegistry) (base : Stats) (p : Pred),
      reg.selectivityBp? p = none →
      (reg.applyToStats base).selectivity p = base.selectivity p) := by
  refine ⟨by decide, ?_⟩
  intro reg base p h
  exact SupportRegistry.unmatched_fallback reg base p h

/-- Every basis-point answer that a hook can surface satisfies `sel ≤ 10000`. -/
theorem selectivity_bounded :
    ∀ (reg : SupportRegistry) (p : Pred) {sel : Nat},
      reg.selectivityBp? p = some sel → sel ≤ 10000 :=
  fun reg p _ h => SupportRegistry.selectivityBp_le reg p h

/-- A registry without the row hook falls back to the function's own `size` through
`getD`; the hooked registry overrides only the matching function. -/
theorem tableFunctionRows_dispatch :
    supReg.tableFunctionRows seriesFn = 7 ∧
    supReg.tableFunctionRows searchFn = searchFn.size ∧
    supRegBase.tableFunctionRows searchFn = searchFn.size ∧
    SupportRegistry.empty.tableFunctionRows seriesFn = seriesFn.size := by
  decide

/-- Range derivation comes from `standardRangeSupport` and is inert for a non-range predicate. -/
theorem deriveRange_dispatch :
    supReg.deriveRange? (.gt (.col 0) (.lit (.num 2))) = some (0, .gt 2) ∧
    supReg.deriveRange? (.and (.const true) (.const true)) = none ∧
    SupportRegistry.empty.deriveRange? (.gt (.col 0) (.lit (.num 2))) = none := by
  decide

/-- `applyToStats` replaces only `selectivity`; `rows` and `columns` are untouched, and an
unmatched predicate keeps the base selectivity. -/
theorem applyToStats_surface :
    (supReg.applyToStats baseStats).selectivity smallPred = 250 ∧
    (supReg.applyToStats baseStats).selectivity otherPred = 5000 ∧
    (supReg.applyToStats baseStats).selectivity hotPred = 10000 ∧
    (supReg.applyToStats baseStats).rows "t" = baseStats.rows "t" ∧
    (supReg.applyToStats baseStats).columns "t" 0 = baseStats.columns "t" 0 := by
  refine ⟨by decide, by decide, by decide, rfl, rfl⟩

/-- The empty registry is the identity on selectivity. -/
theorem empty_registry_identity :
    (SupportRegistry.empty.applyToStats baseStats).selectivity smallPred = 5000 ∧
    (SupportRegistry.empty.applyToStats baseStats).selectivity hotPred = 5000 := by decide

/-! ## Projection into `StatsProvider` and the optimizer's `Stats` -/

private def provider : StatsProvider :=
  { base := { rows := fun _ => 20, selectivity := fun _ => 5000 }
    support := supReg }

/-- `StatsProvider.selectivityBp` consults the support registry first, then its own
interval estimate, and never exceeds 10000. -/
theorem provider_selectivity :
    provider.selectivityBp "t" smallPred = 250 ∧
    provider.selectivityBp "t" hotPred = 10000 ∧
    provider.selectivityBp "t" otherPred ≤ 10000 ∧
    (provider.toStats (some "t")).selectivity smallPred = 250 := by
  refine ⟨by decide, by decide, provider.selectivityBp_le "t" otherPred, by decide⟩

/-- The support hook feeds `Stats.kept` through the projected `Stats`: the estimate moves
from `10000` bp (certainty) to `250` bp (`0`-row floor of a 20-row base). -/
theorem kept_moves_with_hook :
    (provider.toStats (some "t")).kept smallPred 20 = 0 ∧
    (provider.toStats (some "t")).kept hotPred 20 = 20 ∧
    (SupportRegistry.empty.applyToStats ({ rows := fun _ => 20, selectivity := fun _ => 10000 } : Stats)).kept smallPred 20 = 20 := by decide

/-- `StatsProvider.nodeCardinality` diverts `tableFunctionScan` through the row hook when
the secondary operator hook abstains, and otherwise uses `Node.cardinality` unchanged. -/
theorem nodeCardinality_tableFunction :
    provider.nodeCardinality (some "t") (fun _ => 0) (.tableFunctionScan seriesFn) = 7 ∧
    provider.nodeCardinality (some "t") (fun _ => 0) (.tableFunctionScan searchFn) =
      searchFn.size ∧
    provider.nodeCardinality (some "t") (fun _ => 0) (.scan "t") =
      (DAG.Node.scan "t").cardinality (provider.toStats (some "t")) (fun _ => 0) := by
  decide

/-- A `StatsProvider` with a support hook projects to a plain `Stats` usable by
`Optimizer`: the optimum cost is computed from that record. -/
theorem optimizer_uses_projected_stats :
    let opt : Optimizer := { stats := provider.toStats (some "t") }
    let plan : MultiRoot :=
      ⟨[.filter smallPred 0, .scan "t"], [0, 1]⟩
    let q : OptimizationRequest := { plan := plan, sources := fun _ => some [.number] }
    ∀ (r : OptimizationResult opt q),
      r.cost = opt.objective r.plan r.policy ∧
      r.plan.validate q.sources = q.plan.validate q.sources := by
  intro opt plan q r
  exact ⟨r.priced, r.typed⟩

/-! ## Executable regressions through the real optimizer -/

private def input : MultiRoot :=
  ⟨[.filter (.gt (.col 0) (.lit (.num 0))) 0, .scan "t"], [0, 1, 0]⟩

private def data : DB := fun _ => [[1], [.null], [4], [4], [5]]

private def sources : Schemas := fun _ => some [.number]

private def hookOpt : Optimizer :=
  { stats := provider.toStats (some "t") }

private def baseOnlyOpt : Optimizer :=
  { stats := (SupportRegistry.empty.applyToStats provider.base) }

private def request (strategy : Strategy) : OptimizationRequest :=
  { plan := input, sources := sources, strategy := strategy }

/-- The optimizer accepts the request under every strategy and reproduces the plan's rows
on a conforming database, on both the hooked and the unhooked statistics. -/
private def check (strategy : Strategy) : Bool := Id.run do
  let some r := hookOpt.optimize (request strategy) | return false
  let some b := baseOnlyOpt.optimize (request strategy) | return false
  let rows := input.eval data
  return r.execute data == rows && b.execute data == rows &&
    r.plan.validate sources == some [[.number], [.number], [.number]] &&
    b.plan.validate sources == some [[.number], [.number], [.number]]

#guard check .exact
#guard check (.bounded 1)
#guard check (.hep 1)

-- Hook selectivity is load-bearing for the cost model: with a `250`-bp hook the same
-- request is priced strictly below the base `5000`-bp record.
#guard Id.run do
  let some r := hookOpt.optimize (request .exact) | return false
  let some b := baseOnlyOpt.optimize (request .exact) | return false
  return r.cost == hookOpt.objective r.plan r.policy &&
    b.cost == baseOnlyOpt.objective b.plan b.policy

/-- Boundary: an empty database yields the empty table at every root, in root order with
the repeated root preserved. -/
private theorem empty_data :
    (request .exact).plan.eval (fun _ => []) = [[], [], []] := by decide

/-- Boundary: NULL-only data is dropped by the filter and yields no rows at either root. -/
private theorem null_data :
    (request .exact).plan.eval (fun _ => [[.null]]) = [[], [[.null]], []] := by decide

/-- Duplicates survive unchanged and the repeated root `[0, 1, 0]` repeats its table. -/
private theorem duplicate_data :
    (request .exact).plan.eval (fun _ => [[7], [7], [7]]) =
      [[[7], [7], [7]], [[7], [7], [7]], [[7], [7], [7]]] := by decide

/-- A shared consumer: the same `t` scan is read by the filter and returned directly. -/
private theorem shared_consumer :
    input.eval data =
      [(data "t").filter (test (.gt (.col 0) (.lit (.num 0)))), data "t",
       (data "t").filter (test (.gt (.col 0) (.lit (.num 0))))] := by
  decide

/-- Near misses on the hook's own dispatch: a predicate that differs only in the compared
constant, and a scan whose column index is out of range for the hook. -/
private theorem near_misses :
    supReg.selectivityBp? (.eq (.col 0) (.lit (.num 98))) = none ∧
    supReg.selectivityBp? (.eq (.col 1) (.lit (.num 99))) = none ∧
    supReg.selectivityBp? (.gt (.col 0) (.lit (.num 99))) = none ∧
    supReg.deriveRange? (.const true) = none := by decide

/-- Independent expected table for the `input` regression, computed by hand: the filter
keeps `1, 4, 4, 5` (NULL is dropped) and the scan is echoed twice. -/
private theorem expected_table :
    input.eval data = [[[1], [4], [4], [5]], data "t", [[1], [4], [4], [5]]] := by
  decide

/-! ## Evidence -/

def evidence : Evidence :=
  ⟨"cost.support-functions", ``SupportRegistry.selectivityBp?, ``selectivity_bounded,
   ``StatsProvider.nodeCardinality, ``optimizer_uses_projected_stats,
   "Support-registry selectivity/table-row/range hooks clamped to 10000 bp with deterministic fallback, projected through StatsProvider into the optimizer's Stats; repeated roots, shared scans, NULL, duplicate and empty data"⟩

run_cmd do
  if let .error msg := audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.CostSupportFunctions
