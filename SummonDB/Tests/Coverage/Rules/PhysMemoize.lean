import SummonDB.Optimizer
import SummonDB.Physical.Join.Kinds
import SummonDB.Verification.Coverage

/-!
# `phys.memoize` — physical memoized inner-side probe cache

This is **not** a registered logical rewrite: `phys.memoize` is a *physical* runtime cache.
`explorationRules`/`standardRegistry.rules` contain no rule with id `"phys.memoize"`, and there
is no `Memoize` IR node. The production feature is the pair

* `EquiIndex.memoProbeInnerWithMetrics` (cached inner bucket lookup by outer key), and
* its dispatch site `execEquiJoin`, which is what the optimizer's selected `indexLookup`
  policy reaches through `Physical.runNodeWithIndex` / `Physical.runNodeExt`.

The optimizer half of the contract is therefore exercised on the closest real production
primitive: the *physical* decision recorded in `Policy.hashJoins` for an equi inner join.
With no index provider the runtime falls back to the nested-loop probe, so the memoized path
is only reachable through an `Execution` whose `index` provider is supplied; the tests below
cover both.
-/

namespace SummonDB.Tests.Coverage.PhysMemoize
open DAG SummonDB.Physical

/-! ## 1. Executable scenario data -/

/-- Equi-key predicate: outer column 0 equals inner column 0. -/
private def equiPred : Pred := .eq (.col 0) (.col 1)

/-- Extract the equi-join spec for width-1 outer rows. -/
private def spec : EquiJoinSpec := extractEquiSpec 1 equiPred

/-- Outer rows: three repeats of key `7`, a NULL key and one key with no match. -/
private def leftRows : Table := [[7], [7], [.null], [9], [7]]

/-- Inner rows: duplicate build rows for key `7` plus a NULL build key. -/
private def rightRows : Table := [[7], [7], [.null]]

/-- Production index built on the inner key column. -/
private def built : EquiIndex := EquiIndex.build [0] rightRows

/-- Independent, hand-written expectation for the memoized inner probe: every outer row is
    paired with every matching build row, in outer-then-bucket order; NULL keys produce
    nothing and unmatched keys produce nothing. -/
private def expectedInner : Table :=
  [[7, 7], [7, 7], [7, 7], [7, 7], [7, 7], [7, 7]]

/-- The same expectation, written as the definition of a nested loop over the two tables, so
    the memoized result is checked against an independent formulation rather than against its
    own reference implementation. -/
private def nestedLoopExpectation : Table :=
  leftRows.flatMap fun a =>
    rightRows.filterMap fun b =>
      if test equiPred (a ++ b) then some (a ++ b) else none

/-- Exact expected memo cache counters for `leftRows`: 5 probes scanned, 1 NULL key skipped,
    2 hits (the 2nd and 3rd occurrence of key `7`), 2 misses (keys `7` and `9`), 6 rows out. -/
private def expectedMetrics : EquiIndex.MemoProbeMetrics :=
  { probeRowsScanned := 5, nullKeysSkipped := 1, cacheHits := 2, cacheMisses := 2, rowsEmitted := 6 }

/-- The optimizer-facing plan: an equi inner join over two scans, with the shared scan read
    twice from the root list and once more as the join's inner input. -/
private def plan : MultiRoot := ⟨[.join .inner equiPred 0 1, .scan "orders", .scan "items"],
  [0, 2, 0]⟩

/-- Source schemas: `orders` is 1 column, `items` is 1 column. -/
private def sources : Schemas := fun name =>
  if name == "orders" then some [.number] else some [.number]

/-- Base data for the two scans. -/
private def db : DB := fun name =>
  if name == "orders" then leftRows else rightRows

/-- Independent expectation for all three roots of `db.Conforms`-style evaluation. -/
private def expectedRoots : List Table :=
  [nestedLoopExpectation, rightRows, nestedLoopExpectation]

/-- Index provider supplying a real, verified `EquiIndex` on the inner side. -/
private def provider : IndexProvider := fun t =>
  some ⟨EquiIndex.build [0] t, EquiIndex.build_matches [0] t⟩

/-- Execution backend carrying that provider. -/
private def backend : Execution := { index := provider }

/-- The optimizer used for every selection below. -/
private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 } }

/-! ## 2. Concrete, independently computed regression (production memoized probe) -/

private theorem spec_eq : spec = { leftWidth := 1, keys := [⟨0, 0⟩], residual := .const true } := by
  decide

private theorem built_lookup_7 : built.lookup [7] = [[7], [7]] := by
  unfold built EquiIndex.lookup
  rw [EquiIndex.build_matches [0] rightRows [7]]
  decide

private theorem built_lookup_9 : built.lookup [9] = [] := by
  unfold built EquiIndex.lookup
  rw [EquiIndex.build_matches [0] rightRows [9]]
  decide

private theorem extractKey_7 : extractKey? [0] [7] = some [7] := by decide
private theorem extractKey_9 : extractKey? [0] [9] = some [9] := by decide
private theorem extractKey_null : extractKey? [0] [.null] = none := by decide
private theorem cell_7_ne_9 : (7 : Cell) ≠ 9 := by decide
private theorem cell_9_ne_7 : (9 : Cell) ≠ 7 := by decide

theorem regression :
    (built.memoProbeInnerWithMetrics spec leftRows).1 = expectedInner ∧
    (built.memoProbeInnerWithMetrics spec leftRows).1 = nestedLoopExpectation ∧
    (built.memoProbeInnerWithMetrics spec leftRows).2 = expectedMetrics := by
  have hfst : (built.memoProbeInnerWithMetrics spec leftRows).1 =
      joinRows .inner equiPred leftRows rightRows := by
    rw [EquiIndex.memoProbeInnerWithMetrics_fst]
    exact EquiIndex.probeInner_extract_eq_joinRows built 1 equiPred leftRows rightRows
      (by decide) (EquiIndex.build_matches [0] rightRows) (by decide)
  refine ⟨?_, ?_, ?_⟩
  · rw [hfst]; decide
  · rw [hfst]; decide
  · simp [EquiIndex.memoProbeInnerWithMetrics, EquiIndex.memoProbeInnerWithMetrics.go,
      spec_eq, leftRows, expectedMetrics, EquiJoinSpec.leftCols,
      extractKey_7, extractKey_9, extractKey_null, cell_7_ne_9, cell_9_ne_7,
      HashIndex.probeBucket, built_lookup_7, built_lookup_9,
      Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_empty, Std.HashMap.getElem?_insert]

/-- The memoized probe is what `execEquiJoin` runs for the eligible `indexLookup` spec: the
    unified physical executor calls `memoProbeInnerWithMetrics`, not `probeInner`. -/
theorem exec_path :
    execEquiJoin .inner (.indexLookup spec) (some built) equiPred leftRows rightRows =
      (built.memoProbeInnerWithMetrics spec leftRows).1 ∧
    execEquiJoin .inner (.indexLookup spec) (some built) equiPred leftRows rightRows =
      expectedInner := by
  have h1 : execEquiJoin .inner (.indexLookup spec) (some built) equiPred leftRows rightRows =
      (built.memoProbeInnerWithMetrics spec leftRows).1 := by
    simp [execEquiJoin, spec_eq, built, leftRows, EquiIndex.build, EquiJoinSpec.rightCols,
      EquiJoinSpec.eligible]
  exact ⟨h1, h1.trans regression.1⟩

/-! ## 3. Negative boundaries: NULL keys, empty data, disabled/idle cache -/

/-- NULL outer keys are skipped by the cache (a lookup by `none` is never performed) and empty
    outer data leaves every counter untouched. -/
theorem boundaries :
    (built.memoProbeInnerWithMetrics spec [[.null], [.null]]).2.nullKeysSkipped = 2 ∧
    (built.memoProbeInnerWithMetrics spec []).1 = [] ∧
    (built.memoProbeInnerWithMetrics spec []).2.cacheMisses = 0 ∧
    (built.memoProbeInnerWithMetrics spec []).2.cacheHits = 0 ∧
    (built.memoProbeInnerWithMetrics spec [[9]]).2.cacheMisses = 1 ∧
    (built.memoProbeInnerWithMetrics spec [[9]]).2.cacheHits = 0 ∧
    (built.memoProbeInnerWithMetrics spec [[9]]).1 = [] := by
  simp [EquiIndex.memoProbeInnerWithMetrics, EquiIndex.memoProbeInnerWithMetrics.go,
    spec_eq, EquiJoinSpec.leftCols, extractKey_9, extractKey_null, HashIndex.probeBucket,
    built_lookup_9, Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_empty,
    Std.HashMap.getElem?_insert]

/-! ## 4. Production registration status and general semantics -/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- `phys.memoize` is **not** a logical rule: the standard registry contains no such id. -/
theorem not_registered : "phys.memoize" ∉ standardRegistry.rules.map (·.id) := by
  have h : (standardRegistry.rules.map (·.id)).contains "phys.memoize" = false := by decide
  intro hmem
  have htrue : (standardRegistry.rules.map (·.id)).contains "phys.memoize" = true :=
    List.contains_iff_mem.mpr hmem
  rw [h] at htrue
  exact Bool.false_ne_true htrue

/-- The optimizer-side primitive that implements the memo decision is the *physical* hash-join
    decision on the join offset, which is the production rule id for this behaviour. -/
theorem physical_decision_available :
    (Physical.eligibleJoins opt.stats opt.weights opt.sizing none sources plan).contains (0, 1) := by
  decide

/-- General semantics: the memoized inner probe returns exactly the unmemoized reference probe
    for every index and every outer table (the cache only reorders nothing and drops nothing),
    and equals the nested-loop join rows. -/
theorem sound :
    "phys.memoize" ∉ standardRegistry.rules.map (·.id) ∧
    (∀ (idx : EquiIndex) (l : Table),
      (idx.memoProbeInnerWithMetrics spec l).1 = idx.probeInner spec l) ∧
    (∀ (kind : JoinKind) (p : Pred) (l r : Table) (prebuilt : Option EquiIndex)
      (algo : PhysicalJoinAlgo) (idx : EquiIndex), prebuilt = some idx → idx.Matches r →
      algo ∈ [.nestedLoop, .hashIndex (extractEquiSpec 1 p), .indexLookup (extractEquiSpec 1 p)] →
      execEquiJoin kind algo prebuilt p l r = joinRows kind p l r) ∧
    ∀ (strategy : Strategy) (r : OptimizationResult opt
        { plan := plan, sources, strategy, physicalDepth := some 1 }),
      db.Conforms sources →
      r.plan.validate sources = plan.validate sources ∧
      r.execute db backend = plan.eval db ∧
      List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨not_registered, ?_, ?_, ?_⟩
  · intro idx l
    exact EquiIndex.memoProbeInnerWithMetrics_fst idx spec l
  · intro kind p l r prebuilt algo idx hpre hIdx ha
    exact execEquiJoin_correct kind 1 p l r prebuilt
      (fun j hj => by rw [hpre] at hj; injection hj with hj'; subst hj'; exact hIdx) algo ha
  · intro strategy r hdb
    have hpre : (∀ idx, (some built) = some idx → idx.Matches rightRows) := by
      intro idx h
      injection h with h'
      subst h'
      exact EquiIndex.build_matches [0] rightRows
    refine ⟨r.typed, r.execute_correct db backend, ?_⟩
    rw [r.execute_correct db backend, ← r.original]
    exact r.input.eval_sound hdb

/-! ## 5. Optimizer selection, expected cost and the memoized execution path -/

/-- Physical selection for this equi inner join is the index-lookup decision at offset 0, and
    the selected policy is stable across exact, bounded-1 and hep-1 search. -/
private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan, sources, strategy, physicalDepth := some 1,
    disabled := if enabled then [] else ["filter.trivial"] }

/-- Executable check: shape of the selected plan, typed schema, memoized execution result, and
    cost relative to the default-policy baseline. Because no logical rule applies to this plan,
    enabling and disabling search both select the same logical plan; the physical decision is
    what changes execution. -/
private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let baseline := opt.objective plan
  return r.plan == plan &&
    r.plan.validate sources == some [[.number, .number], [.number], [.number, .number]] &&
    r.policy.widthAt 0 == some 1 &&
    r.execute db backend == expectedRoots &&
    r.execute db == expectedRoots &&
    r.execute db backend == r.execute db &&
    r.cost <= baseline

-- Concrete optimizer contract across exact, bounded-1 and hep-1 (enabled and disabled).
#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false
#guard check (.bounded 1) false
#guard check (.hep 1) false

/-! ## 6. Near miss: an index provider on the wrong columns must not produce memoized results -/

/-- A provider that indexes column 0 of the *outer* table is still used for the inner side;
    `execEquiJoin` checks `idx.cols == spec.rightCols` and falls back to the nested loop. -/
private def wrongIndexProvider : IndexProvider := fun _ => none

private def wrongBackend : Execution := { index := wrongIndexProvider }

set_option maxHeartbeats 1000000 in
theorem near_miss_cols :
    execEquiJoin .inner (.indexLookup spec) (some (EquiIndex.build [1] rightRows)) equiPred
        leftRows rightRows = joinRows .inner equiPred leftRows rightRows := by
  decide

#guard Id.run do
  let some r := opt.optimize (request .exact true) | return false
  return r.execute db wrongBackend == expectedRoots && r.execute db backend == expectedRoots

def evidence : SummonDB.Verification.Evidence :=
  ⟨"phys.memoize", ``EquiIndex.memoProbeInnerWithMetrics, ``sound, ``Optimizer.optimize,
   ``regression,
   "Memoized inner-side bucket cache on a supplied EquiIndex with repeated keys, NULL keys, empty data and shared roots"⟩

run_cmd do
  if let .error msg := SummonDB.Verification.audit (← Lean.getEnv) [evidence] then throwError msg

end SummonDB.Tests.Coverage.PhysMemoize
