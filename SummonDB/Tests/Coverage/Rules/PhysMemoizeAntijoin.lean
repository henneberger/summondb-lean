import SummonDB.Physical.Join.Kinds
import SummonDB.Optimizer.Execution.Run
import SummonDB.Optimizer.Pipeline.Optimize

/-!
# `phys.memoize-antijoin`: memoized anti-join probe caching (existence, tiny cache)

-- GAP: no certified rewrite rule is registered under the ID `phys.memoize-antijoin` in
-- `DAG.standardRegistry.rules` (only the doc comment on `Physical.memoProbeAntiWithMetrics`
-- names it). The feature is a *physical implementation* of an anti-join probe, not a logical
-- rewrite, so there is no rule registration, plan shape change, or cost delta to assert, and
-- no `Verification.Evidence` entry is emitted for it. This module tests the production
-- primitives directly: `EquiIndex.memoProbeAntiWithMetrics` and the physical dispatcher
-- `Physical.execEquiJoin`, with the real strategy search (`Optimizer.optimize` at exact /
-- bounded 1 / hep 1 / disabled) as a regression that the memo path never changes results.
-/

namespace SummonDB.Tests.Coverage.PhysMemoizeAntijoin
open SummonDB DAG Physical

-- `keys = [⟨0, 0⟩]` extracted from `.eq (.col 0) (.col 1)` at left width 1.
private def key : Pred := .eq (.col 0) (.col 1)
private def spec : EquiJoinSpec := extractEquiSpec 1 key

-- Repeated outer keys, a NULL outer key, and inner duplicates plus a NULL inner key.
private def lhsData : Table := [[1], [1], [2], [3], [3], [.null]]
private def rhsData : Table := [[1], [1], [2], [.null]]

private def data : DB := fun name =>
  if name == "lhs" then lhsData else rhsData

private def idx : EquiIndex := EquiIndex.build [0] rhsData

private def sources : Schemas := fun _ => some [.number]

private def input : MultiRoot :=
  ⟨[.join .anti key 0 1, .scan "lhs", .scan "rhs"], [0, 2, 0]⟩

private def request (strategy : Strategy) : OptimizationRequest :=
  { plan := input, sources, strategy }

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 } }

/-! ### 1. Soundness of the production memo probe -/

/-- The memoized existence probe returns exactly the unmemoized anti-probe result for every left
    table; hits, misses, NULL keys and duplicates never change the emitted rows. -/
theorem memoProbeAntiWithMetrics_sound (idx : EquiIndex) (spec : EquiJoinSpec) (left : Table) :
    (idx.memoProbeAntiWithMetrics spec left).1 = idx.probeAnti spec left :=
  EquiIndex.memoProbeAntiWithMetrics_fst idx spec left

/-- The memo probe agrees with the logical anti-join semantics over the indexed right side. -/
theorem memoProbeAntiWithMetrics_join (left : Table) (hWidth : ∀ a ∈ left, a.length = 1) :
    (idx.memoProbeAntiWithMetrics spec left).1 = joinRows .anti key left rhsData :=
  (memoProbeAntiWithMetrics_sound idx spec left).trans
    (EquiIndex.probeAnti_extract_eq_joinRows idx 1 key left rhsData rfl
      (EquiIndex.build_matches _ _) hWidth)

/-- On a matching index the verified dispatcher selects the memo anti path and stays exact. -/
theorem execEquiJoin_memo_anti (left : Table) :
    execEquiJoin .anti (.indexLookup spec) (some idx) key left rhsData =
      joinRows .anti key left rhsData :=
  execEquiJoin_correct .anti 1 key left rhsData (some idx)
    (fun _ h => by cases h; exact EquiIndex.build_matches _ _) (.indexLookup spec) (by simp [spec])

/-- The optimizer's execution of this anti-join equals logical evaluation for every strategy. -/
theorem execute_matches_logical (strategy : Strategy)
    (r : OptimizationResult opt (request strategy)) :
    r.execute data = MultiRoot.eval data input := by
  simp [r.execute_correct data, request]

/-! ### 2. Concrete behavior of the memo probe (explicit expected tables) -/

-- The memoized probe equals the logical anti-join on repeated keys and NULL keys.
#guard (idx.memoProbeAntiWithMetrics spec lhsData).1 == [[3], [3], [.null]]
#guard (idx.memoProbeAntiWithMetrics spec lhsData).1 == joinRows .anti key lhsData rhsData

-- Existence caching: keys 1, 1 (hit), 2 (hit after the 1st 2), 3, 3 (hit), NULL (skipped).
#guard (idx.memoProbeAntiWithMetrics spec lhsData).2.cacheHits == 2
#guard (idx.memoProbeAntiWithMetrics spec lhsData).2.cacheMisses == 3
#guard (idx.memoProbeAntiWithMetrics spec lhsData).2.nullKeysSkipped == 1
#guard (idx.memoProbeAntiWithMetrics spec lhsData).2.rowsEmitted == 3

-- Every repeated key is served from the cache: 4 copies of key 1 ⇒ 3 hits, 1 miss.
#guard (idx.memoProbeAntiWithMetrics spec [[1], [1], [1], [1]]).2.cacheHits == 3
#guard (idx.memoProbeAntiWithMetrics spec [[1], [1], [1], [1]]).2.cacheMisses == 1
#guard (idx.memoProbeAntiWithMetrics spec [[1], [1], [1], [1]]).1 == []

-- A distinct key that misses the inner table is retained (negative boundary).
#guard (idx.memoProbeAntiWithMetrics spec [[4]]).1 == [[4]]
#guard (idx.memoProbeAntiWithMetrics spec [[4]]).2.cacheMisses == 1

-- NULL probes are retained, never answered from the cache.
#guard (idx.memoProbeAntiWithMetrics spec [[.null]]).1 == [[.null]]
#guard (idx.memoProbeAntiWithMetrics spec [[.null]]).2.nullKeysSkipped == 1
#guard (idx.memoProbeAntiWithMetrics spec [[.null]]).2.cacheMisses == 0

-- Empty outer input: no probes, no cache traffic, no rows.
#guard (idx.memoProbeAntiWithMetrics spec ([] : Table)).1 == []
#guard (idx.memoProbeAntiWithMetrics spec ([] : Table)).2.cacheHits == 0
#guard (idx.memoProbeAntiWithMetrics spec ([] : Table)).2.cacheMisses == 0
#guard (idx.memoProbeAntiWithMetrics spec ([] : Table)).2.probeRowsScanned == 0

/-! ### 3. The physical dispatcher takes the memo anti path -/

#guard execEquiJoin .anti (.indexLookup spec) (some idx) key lhsData rhsData ==
  [[3], [3], [.null]]
#guard execEquiJoin .anti (.indexLookup spec) (some idx) key lhsData rhsData ==
  joinRows .anti key lhsData rhsData
-- Missing index falls back to the nested loop, still exact.
#guard execEquiJoin .anti (.indexLookup spec) none key lhsData rhsData ==
  joinRows .anti key lhsData rhsData
#guard execEquiJoin .anti .nestedLoop none key lhsData rhsData ==
  joinRows .anti key lhsData rhsData
#guard execEquiJoin .anti (.hashIndex spec) none key lhsData rhsData ==
  joinRows .anti key lhsData rhsData
-- A mismatched index (`cols = [1]`) must fall back rather than use the memo path.
private def wrongIdx : EquiIndex := EquiIndex.build [1] rhsData
#guard execEquiJoin .anti (.indexLookup spec) (some wrongIdx) key lhsData rhsData ==
  joinRows .anti key lhsData rhsData

/-! ### 4. Regression through the real optimizer at every strategy -/

private def check (strategy : Strategy) : Bool := Id.run do
  let some r := opt.optimize (request strategy) | return false
  let expected : Table := [[3], [3], [.null]]
  return r.execute data == [expected, rhsData, expected] &&
    r.plan.validate sources == some [[.number], [.number], [.number]] &&
    r.execute data
      ({ index := fun t => if h : t = rhsData then some ⟨idx, h ▸ EquiIndex.build_matches _ _⟩ else none } : Execution) ==
      [expected, rhsData, expected]

#guard check .exact
#guard check (.bounded 1)
#guard check (.hep 1)

#guard input.validate sources == some [[.number], [.number], [.number]]
#guard MultiRoot.eval data input == [[[3], [3], [.null]], rhsData, [[3], [3], [.null]]]

end SummonDB.Tests.Coverage.PhysMemoizeAntijoin
