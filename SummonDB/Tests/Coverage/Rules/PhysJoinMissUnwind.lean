import SummonDB.Optimizer
import SummonDB.Verification.Coverage

/-!
# `phys.join-miss-unwind` — TreeTracker-style join loop unwinding & auto-index pruning

## Scope finding

There is no registered rule with id `phys.join-miss-unwind`, no IR node, and no plan-level
pass that implements TreeTracker / Yannakakis-style *backjumping*: production has no
primitive that unwinds a multi-way nested loop directly back to the innermost outer loop
producing the failing join key, and no pass that prunes a dead key from a single-parent
ephemeral automatic index.

`-- GAP: no registered rule "phys.join-miss-unwind" exists, so no `Evidence` is emitted.`

## The closest real production primitive on the same code path

`SummonDB.Physical.EquiIndex.memoProbeInnerWithMetrics` is the production inner-join loop:
for every outer row it derives the join key from the outer side only and probes the
build-side hash index. The situation the topic describes (`C` joining directly on a key
from `A`, independent of the intermediate loop) is exactly this shape: the probe key is a
function of the outer row alone, so a failed lookup repeats identically for every
intermediate row. Production's answer is a **memoized key cache** that collapses all
repeated probes of one key into a single bucket lookup, plus exact runtime counters
(`cacheHits`, `cacheMisses`, `indexLookups`, `nullKeysSkipped`, `rowsEmitted`).

`SummonDB.Physical.EquiIndex.domainFilter` is the production *key-domain pre-filter*
("sideways information passing"): it removes outer rows whose build-side key bucket is
absent — the same rows an unwinding loop would skip — and is certified sound only for
inner and semi equi-joins (`domainFilter_inner_eq`, `domainFilter_semi_eq`) and unsound
for anti joins.

`SummonDB.Physical.selectEquiJoin` / `execEquiJoin` is the production selection and
execution path used by `Optimizer.optimize` through `Execution.runNode`.

## What this file checks

* exact production semantics of the memoized inner loop (`probeInner` equality),
* exact operation accounting, including a strict reduction over a naive per-row probe,
* positive and negative boundary inputs of the key-domain pre-filter (empty build side,
  NULL-only build side, absent key, NULL outer key, and the anti-join unsoundness),
* an independently stated expected row table,
* `Optimizer.optimize` on the modelled plan at `.exact`, `.bounded 1`, `.hep 1` and a
  disabled-registry run: selected plan, typed schema and executed rows at every root,
* one negated near miss (a disjunctive predicate is not an equi join).
-/

namespace SummonDB.Tests.Coverage.PhysJoinMissUnwind
open DAG Verification

/-! ## The modelled `Loop(a) -> Loop(b) -> Lookup(c by a.id)` join loop -/

/-- Build side `C` keyed by `C.a_id`. `4` is duplicated, so a matching key emits twice. -/
private def cTable : Table := [[1], [4], [4]]

/-- Outer probe rows: a repeated key (`4` twice), a matching key (`1`), a NULL key and
    an absent key (`9`) — the miss that an unwinding loop would skip. -/
private def probeTable : Table := [[4], [1], [.null], [4], [9]]

/-- The production `EquiIndex` over `C` on the key column. -/
private def idx : Physical.EquiIndex := Physical.EquiIndex.build [0] cTable

/-- The equi-join predicate `a.id = C.a_id` on a one-column left row. -/
private def pred : Pred := .eq (.col 0) (.col 1)

private def spec : Physical.EquiJoinSpec := Physical.extractEquiSpec 1 pred

/-- Independent explicit expected table for the loop: `4` matches twice in `C` and is
    probed twice, `1` matches once, NULL and `9` never match. -/
private def expectedRows : Table :=
  [[4, 4], [4, 4], [1, 1], [4, 4], [4, 4]]

private def width : ∀ a ∈ probeTable, a.length = 1 := by
  intro a ha; simp_all [probeTable]

/-! ## Registry inventory: the topic is not a certified logical rewrite -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- Negative control: no standard rule carries the topic id, so this is not a certified
    logical rewrite and an `Evidence` entry would be fabricated. -/
theorem topicNotRegistered :
    ("phys.join-miss-unwind" ∈ standardRegistry.rules.map (·.id)) = false := by decide

/-- No registered rule id even mentions loop unwinding. -/
theorem noUnwindRule :
    (standardRegistry.rules.map (·.id)).filter (·.contains "unwind") = [] := by decide

/-! ## Production contract of the memoized inner loop -/

/-- The extracted physical spec: one cross-side key equality, trivial residual, eligible. -/
theorem spec_shape :
    spec.keys = [⟨0, 0⟩] ∧ spec.residual = .const true ∧ spec.eligible = true ∧
    spec.leftCols = [0] ∧ spec.rightCols = [0] ∧ spec.leftWidth = 1 := by decide

/-- The built index really indexes `cTable` on column `0`. -/
theorem index_matches : idx.Matches cTable :=
  Physical.EquiIndex.build_matches [0] cTable

/-- Selection never exceeds the nested-loop baseline price. -/
theorem select_le_baseline :
    (Physical.selectEquiJoin {} {} .inner [.number] probeTable.length cTable.length pred).estimatedCost
      ≤ Physical.estimateInnerJoinCost {} probeTable.length cTable.length pred
          .nestedLoop {} {} := by
  exact Physical.selectEquiJoin_le {} {} .inner [.number] _ _ pred

/-- **Exactness**: the memoized production loop returns exactly the non-memoized
    reference probe result. -/
theorem probeInner_exact :
    (idx.memoProbeInnerWithMetrics spec probeTable).1 =
      idx.probeInner spec probeTable :=
  Physical.EquiIndex.memoProbeInnerWithMetrics_fst idx spec probeTable

/-- The memoized loop emits the independently stated expected table. -/
theorem probeInner_expected :
    (idx.memoProbeInnerWithMetrics spec probeTable).1 = expectedRows := by decide

/-- **Accounting**: every outer row is probed once; the repeated key `4` is looked up
    once and served from the memo cache for its remaining occurrences; the NULL key is
    skipped; the emitted row count equals the output length. -/
theorem probeInner_accounting :
    probeTable.length = 5 ∧ expectedRows.length = 5 ∧
    (idx.memoProbeInnerWithMetrics spec probeTable).2.probeRowsScanned = 5 ∧
    (idx.memoProbeInnerWithMetrics spec probeTable).2.cacheMisses = 3 ∧
    (idx.memoProbeInnerWithMetrics spec probeTable).2.cacheHits = 1 ∧
    (idx.memoProbeInnerWithMetrics spec probeTable).2.nullKeysSkipped = 1 ∧
    (idx.memoProbeInnerWithMetrics spec probeTable).2.indexLookups = 4 ∧
    (idx.memoProbeInnerWithMetrics spec probeTable).2.rowsEmitted = 5 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide⟩

/-- **Independent regression**: (a) the memo loop equals the reference probe, which
    equals the relational nested-loop formulation; (b) it performs strictly fewer index
    lookups than a naive per-row probe (4 for 5 outer rows) while emitting the expected
    table; (c) the accounting totals are exact; (d) the key-domain pre-filter keeps
    exactly the rows that have a build-side key. -/
theorem regression :
    (idx.memoProbeInnerWithMetrics spec probeTable).1 =
        Physical.joinRows .inner pred probeTable cTable ∧
    (idx.memoProbeInnerWithMetrics spec probeTable).1 = expectedRows ∧
    (idx.memoProbeInnerWithMetrics spec probeTable).2.indexLookups < probeTable.length ∧
    (idx.memoProbeInnerWithMetrics spec probeTable).2.probeRowsScanned =
        probeTable.length ∧
    (idx.memoProbeInnerWithMetrics spec probeTable).2.indexLookups +
        (idx.memoProbeInnerWithMetrics spec probeTable).2.nullKeysSkipped =
          probeTable.length ∧
    (idx.memoProbeInnerWithMetrics spec probeTable).2.rowsEmitted =
        expectedRows.length ∧
    idx.domainFilter spec.leftCols probeTable = [[4], [1], [4]] ∧
    idx.domainFilter spec.leftCols probeTable.length = 3 := by
  have hjoin : idx.probeInner spec probeTable =
      Physical.joinRows .inner pred probeTable cTable :=
    Physical.EquiIndex.probeInner_extract_eq_joinRows idx 1 pred probeTable cTable
      rfl index_matches width
  have hacc := Physical.EquiIndex.probeInnerWithMetrics_accounting idx spec probeTable
  refine ⟨by rw [probeInner_exact, hjoin], probeInner_expected, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show (idx.memoProbeInnerWithMetrics spec probeTable).2.indexLookups = 4 by decide,
        show probeTable.length = 5 by decide]
    decide
  · exact hacc.1
  · exact hacc.2.1
  · exact hacc.2.2
  · decide
  · decide

/-! ## Positive and negative boundary inputs of the key-domain pre-filter -/

/-- A NULL-only build side has no buckets, so both the pre-filter and the probe are empty. -/
theorem build_null_only :
    (Physical.EquiIndex.build [0] [[.null], [.null]]).bucketCount = 0 ∧
    (Physical.EquiIndex.build [0] [[.null], [.null]]).domainFilter spec.leftCols probeTable = [] ∧
    (Physical.EquiIndex.build [0] [[.null], [.null]]).probeInner spec probeTable = [] := by
  refine ⟨by decide, by decide, by decide⟩

/-- An absent outer key is exactly the miss an unwinding loop would skip: the pre-filter
    drops it and the probe emits nothing for it. -/
theorem absent_key_miss :
    idx.domainFilter spec.leftCols [[9], [7]] = [] ∧
    idx.probeInner spec [[9], [7]] = [] := by
  refine ⟨by decide, by decide⟩

/-- A NULL outer key can never satisfy an inner equality: filtered out, no rows. -/
theorem null_outer_key :
    idx.domainFilter spec.leftCols [[.null]] = [] ∧
    idx.probeInner spec [[.null]] = [] := by
  refine ⟨by decide, by decide⟩

/-- The pre-filter is certified for inner and semi joins on this loop. -/
theorem domainFilter_sound_inner :
    Physical.joinRows .inner pred
        (idx.domainFilter spec.leftCols probeTable) cTable =
      Physical.joinRows .inner pred probeTable cTable :=
  Physical.EquiIndex.domainFilter_inner_eq idx 1 pred probeTable cTable
    rfl index_matches width

theorem domainFilter_sound_semi :
    Physical.joinRows .semi pred
        (idx.domainFilter spec.leftCols probeTable) cTable =
      Physical.joinRows .semi pred probeTable cTable :=
  Physical.EquiIndex.domainFilter_semi_eq idx 1 pred probeTable cTable
    rfl index_matches width

/-- **Negative boundary**: the pre-filter is UNSOUND for anti joins — the unmatched rows
    must be retained, so removing keys by build-domain membership changes the answer. -/
theorem domainFilter_unsound_anti :
    Physical.joinRows .anti pred
        (idx.domainFilter spec.leftCols probeTable) cTable ≠
      Physical.joinRows .anti pred probeTable cTable := by decide

/-! ## Optimizer: actual selection at each root -/

/-- The modelled loop: node 0 is the inner join of the probe scan (1) with the build scan
    (2); the join is a repeated root and the build scan is a shared consumer. -/
private def plan : MultiRoot :=
  ⟨[.join .inner pred 0 0, .scan "probe", .scan "C"], [0, 2, 0]⟩

private def sources : Schemas := fun _ => some [.number]

private def data : DB := fun n => if n == "probe" then probeTable else cTable

/-- Explicit expected root tables in root order, preserving the duplicate root `0`. -/
private def expectedRoots : List Table :=
  [Physical.joinRows .inner pred probeTable cTable, cTable,
   Physical.joinRows .inner pred probeTable cTable]

private def expectedSchema : List Schema := [[.number, .number], [.number], [.number]]

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 } }

private def request (strategy : Strategy) (disabled : List String := []) :
    OptimizationRequest :=
  { plan, sources, strategy, disabled }

/-- The plan type-checks and preserves root count, order and the duplicate root. -/
theorem plan_typed : plan.validate sources = some expectedSchema := by decide

/-- The plan has the three roots in the explicit order. -/
theorem plan_roots : plan.roots = [0, 2, 0] := by decide

/-- The build scan is shared by two roots (the duplicated root `0`). -/
theorem build_scan_shared :
    SummonDB.Cost.multiRootDemand plan.roots 2 = 2 ∧
    SummonDB.Cost.multiRootDemand plan.roots 0 = 2 ∧
    SummonDB.Cost.multiRootDemand plan.roots 1 = 0 := by decide

private def backend : Execution :=
  { index := fun t => some ⟨Physical.EquiIndex.build [0] t,
      Physical.EquiIndex.build_matches _ _⟩ }

/-- Actual `Optimizer.optimize` selection: the plan is accepted, the modelled loop is
    ineligible for a richer logical rewrite (`phys.join-miss-unwind` is unregistered),
    so the selected plan is the input plan, its typed schema is unchanged, and both the
    default and the index-providing backends reproduce the explicit expected tables. -/
private def check (strategy : Strategy) (disabled : List String := []) : Bool := Id.run do
  let some r := opt.optimize (request strategy disabled) | return false
  let rows := Physical.joinRows .inner pred probeTable cTable
  return r.plan == plan &&
    r.plan.validate sources == some expectedSchema &&
    r.execute data == expectedRoots &&
    r.execute data backend == expectedRoots &&
    r.execute data backend == [rows, cTable, rows] &&
    r.cost == opt.objective plan

#guard check .exact
#guard check (.bounded 1)
#guard check (.hep 1)
#guard check .exact (standardRegistry.rules.map (·.id))

-- The optimizer's objective of the modelled plan is a concrete independent value: the
-- join node and both scans are charged, and an untransformed plan cannot be repriced
-- below its own objective.
#guard (opt.optimize (request .exact)).any fun r => r.cost ≤ opt.objective plan

/-! ## Near miss: a disjunctive predicate is not an equi join -/

/-- A join predicate with a disjunct is not recognized as an equi join: the extracted
    spec has no keys and is ineligible, so the memoized/pre-filtered path is never taken
    (the production path falls back to the reference nested loop). -/
theorem nearMiss_not_eligible :
    (Physical.extractEquiSpec 1 (.or (.eq (.col 0) (.col 1)) (.gt (.col 0) (.lit 0)))).eligible
        = false ∧
    (Physical.extractEquiSpec 1 (.or (.eq (.col 0) (.col 1)) (.gt (.col 0) (.lit 0)))).keys
        = [] ∧
    (Physical.extractEquiSpec 1 (.eq (.col 0) (.lit 3))).eligible = false := by
  refine ⟨by decide, by decide, by decide⟩

end SummonDB.Tests.Coverage.PhysJoinMissUnwind
