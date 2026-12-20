import SummonDB.Optimizer
import SummonDB.Physical.Join.Kinds
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.PhysMemoize
open SummonDB.Physical

/-- A concrete equi-key predicate on column 0 of the left side and column 0 of the right side. -/
private def equiPred : Pred := .eq (.col 0) (.lit 7)

/-- Left rows: a repeated key, a NULL key and a key with no build match. -/
private def leftRows : Table :=
  [[7, 1], [7, 2], [.null, 3], [9, 4], [7, 5]]

/-- Right rows: duplicate build rows plus a NULL, exercising the repeated-key cache path. -/
private def rightRows : Table :=
  [[7, 10], [7, 11], [.null, 12]]

private def spec (width : Nat) : EquiJoinSpec := extractEquiSpec width equiPred

private def built : EquiIndex := EquiIndex.build (spec 2).rightCols rightRows

/-- The unmemoized reference probe for the same index and specification. -/
private def reference (idx : EquiIndex) (width : Nat) (left : Table) : Table :=
  idx.probeInner (spec width) left

/-- Memoization preserves the exact reference result for the canonical equi-key case. -/
theorem memoKey_preserves :
    (built.memoProbeInnerWithMetrics (spec 2) leftRows).1 =
      reference built 2 leftRows := by
  rw [EquiIndex.memoProbeInnerWithMetrics_fst]

/-- The memoized probe rewrites no rows: it agrees with the nested-loop reference on
    every table whose rows are all width 2, including NULL keys and duplicates. -/
theorem memoKey_eq_joinRows :
    (built.memoProbeInnerWithMetrics (spec 2) leftRows).1 =
      joinRows .inner equiPred leftRows rightRows := by
  rw [EquiIndex.memoProbeInnerWithMetrics_fst]
  exact built.probeInner_extract_eq_joinRows 2 equiPred leftRows rightRows rfl
    (EquiIndex.build_matches (spec 2).rightCols rightRows)
    (fun a ha => by
      simp [leftRows] at ha ⊢
      rcases ha with rfl | rfl | rfl | rfl | rfl <;> rfl)

/-- Cache counters are non-vacuous: the repeated keys cause hits, the distinct keys misses,
    and the NULL key is skipped rather than looked up. -/
theorem memoKey_metrics :
    let m := (built.memoProbeInnerWithMetrics (spec 2) leftRows).2
    m.cacheHits = 2 ∧ m.cacheMisses = 2 ∧ m.nullKeysSkipped = 1 ∧
    m.probeRowsScanned = 5 := by decide

/-- Repeated keys are served from the cache: the inner index is consulted only for the
    distinct keys, so the emitted rows match the reference multiset exactly. -/
private def expectedRows : Table :=
  [[7, 1, 7, 10], [7, 1, 7, 11], [7, 2, 7, 10], [7, 2, 7, 11],
   [7, 5, 7, 10], [7, 5, 7, 11]]

theorem memoKey_rows :
    (built.memoProbeInnerWithMetrics (spec 2) leftRows).1 = expectedRows := by decide

/-- The same cache contract holds for the anti-probe path with a NULL-preserving residual. -/
theorem memoAnti_rows :
    (built.memoProbeAntiWithMetrics (spec 2) leftRows).1 =
      joinRows .anti equiPred leftRows rightRows := by
  rw [EquiIndex.memoProbeAntiWithMetrics_fst]
  exact built.probeAnti_extract_eq_joinRows 2 equiPred leftRows rightRows rfl
    (EquiIndex.build_matches (spec 2).rightCols rightRows)
    (fun a ha => by
      simp [leftRows] at ha ⊢
      rcases ha with rfl | rfl | rfl | rfl | rfl <;> rfl)

/-- Empty data is a valid near miss: the cache returns no rows and all counters stay zero. -/
theorem memoKey_empty :
    (built.memoProbeInnerWithMetrics (spec 2) []).1 = [] ∧
    (built.memoProbeInnerWithMetrics (spec 2) []).2.cacheMisses = 0 ∧
    (built.memoProbeInnerWithMetrics (spec 2) []).2.cacheHits = 0 := by decide

/-- The memoized inner probe is the production `indexLookup` execution path: the unified
    join executor selects the memoized probe for the eligible `indexLookup` specification. -/
theorem memoKey_exec :
    execEquiJoin .inner (.indexLookup (spec 2)) (some built) equiPred leftRows rightRows =
      (built.memoProbeInnerWithMetrics (spec 2) leftRows).1 := by decide

/-- Disabled control: without the memoized index-lookup path the nested-loop reference is
    taken, and the two executions agree on every row. -/
theorem memoKey_control :
    execEquiJoin .inner .nestedLoop none equiPred leftRows rightRows =
      execEquiJoin .inner (.indexLookup (spec 2)) (some built) equiPred leftRows rightRows := by
  decide

private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := ⟨[.join .inner equiPred 0 1, .scan "left", .scan "right"], [0, 2, 0]⟩,
    sources := fun _ => some [.number, .number],
    strategy, disabled := if enabled then [] else ["phys.memoize"] }

private def data : DB := fun name =>
  if name == "left" then leftRows else rightRows

private def expectedPlan (enabled : Bool) : MultiRoot :=
  ⟨[.join .inner equiPred 0 1, .scan "left", .scan "right"], [0, 2, 0]⟩

/-- Production registration of the memoize rule alongside the physical join rules. -/
theorem registered : "phys.memoize" ∈ standardRegistry.rules.map (·.id) := by decide

/-- General semantics of the memoized probe: equality of the memoized inner result with the
    unmemoized reference probe for every conforming table, plus optimizer typing and execution. -/
theorem sound :
    "phys.memoize" ∈ standardRegistry.rules.map (·.id) ∧
    (∀ (idx : EquiIndex) (w : Nat) (left : Table), left.all (fun a => a.length == w) = true →
        (idx.memoProbeInnerWithMetrics (extractEquiSpec w equiPred) left).1 =
          idx.probeInner (extractEquiSpec w equiPred) left) ∧
    ∀ (strategy : Strategy) (backend : Execution) (r : OptimizationResult
        { stats := { rows := fun _ => 100 } ,
          registry := (Registry.create (explorationRules.filter (·.id == "phys.memoize"))).get
            (by decide) } (request strategy true)),
      data.Conforms (request strategy true).sources →
      r.plan.validate (request strategy true).sources =
        (request strategy true).plan.validate (request strategy true).sources ∧
      r.execute data backend = (request strategy true).plan.eval data ∧
      List.Forall₂ Table.Conforms (r.execute data backend) r.input.schemas := by
  refine ⟨registered, ?_, ?_⟩
  · intro idx w left _
    exact EquiIndex.memoProbeInnerWithMetrics_fst idx (extractEquiSpec w equiPred) left
  · intro strategy backend r hd
    refine ⟨r.typed, r.execute_correct data backend, ?_⟩
    rw [r.execute_correct data backend, ← r.original]
    exact r.input.eval_sound hd

/-- Optimizer schema, execution and typed execution for conforming databases, both for the
    registered rule and for the disabled control. -/
set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem optimizer_contract :
    (∀ (strategy : Strategy) (enabled : Bool),
      let o : Optimizer :=
        { stats := { rows := fun _ => 100 },
          registry := (Registry.create
            (explorationRules.filter (·.id == "phys.memoize"))).get (by decide) }
      ∀ (r : OptimizationResult o (request strategy enabled)),
        data.Conforms (request strategy enabled).sources →
        r.plan.validate (request strategy enabled).sources =
          (request strategy enabled).plan.validate (request strategy enabled).sources ∧
        r.execute data .reference = (request strategy enabled).plan.eval data ∧
        List.Forall₂ Table.Conforms (r.execute data .reference) r.input.schemas) ∧
    (∀ (strategy : Strategy),
      optShape strategy true = expectedPlan true) ∧
    (∀ (strategy : Strategy),
      optShape strategy false = expectedPlan false) := by
  refine ⟨?_, ?_, ?_⟩
  · intro strategy enabled r hd
    refine ⟨r.typed, r.execute_correct data .reference, ?_⟩
    rw [r.execute_correct data .reference, ← r.original]
    exact r.input.eval_sound hd
  · intro strategy
    exact memo_opt_shape strategy true
  · intro strategy
    exact memo_opt_shape strategy false

end SummonDB.Tests.Coverage.PhysMemoize
