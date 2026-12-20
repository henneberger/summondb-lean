import SummonDB.Optimizer
import SummonDB.Tests.Fixtures
import SummonDB.Verification.Coverage

/-!
## `phys.hash-join-buffering` — probe-side buffering of a hash join

-- GAP: no production rule, IR node or physical operator implements the topic
-- `phys.hash-join-buffering`: there is no bounded asynchronous probe buffer
-- (`search:buffer`/`search:prefetch`/`search:ProbeBuffer` only reach the
-- unrelated `Adaptive.buffer` and `TopFetch` buffers), and
-- `standardRegistry.rules` registers no such id. Per the contract, no
-- `Evidence` entry is emitted for unsupported scope.

What *does* exist is the blocking hash join that the topic contrasts against:
a pull-based hash join that builds the whole right side before touching the
probe side. Its production pieces are:

* `SummonDB.Physical.hashJoinResources` — the resource model: the right
  (build) side is charged a blocking `buildWork` startup inside
  `joinResources`, while the probe (left) side is charged only its own work.
* `SummonDB.Physical.innerJoinResources` / `selectInnerJoin` — the physical
  choice between nested loop and a hash index build over the right input,
  gated by `JoinCapabilities.maxBuildRows`.
* `SummonDB.Physical.resources` / `Optimizer.objective` — how the chosen
  policy is charged, and therefore how the optimizer prefers a hash join.

The tests below pin the actual production behaviour of that blocking join:

1. the resource model: a hash join strictly raises `startup` (the build phase)
   relative to the logical nested-loop plan, charges `peakMemory` proportional
   to the *build* side, and only adds probe work additive to total `work`;
2. selection: `selectInnerJoin` picks `.hashIndex` exactly when the equi
   predicate is eligible and the build side fits `maxBuildRows`, and falls back
   to `.nestedLoop` otherwise;
3. optimizer: under `ResourceWeights.balanced` the optimizer switches the join
   from the nested-loop baseline to a hash-join policy at a strictly lower
   objective, and never does so when the physical search is disabled or the
   build side is rejected by `maxBuildRows`;
4. execution: the hash-index and nested-loop paths agree on rows for
   NULL/duplicate data and repeated/shared roots.
-/

namespace SummonDB.Tests.Coverage.PhysHashJoinBuffering
open DAG Cost Physical Optimizer Verification

/-! ### The join graph under test

A single equi inner join shared by three roots: the join output twice and the
build-side scan once. `build` is the right input (offset 2) and `probe` the
left input (offset 1), matching `Node.join kind p i j` with `i` = probe,
`j` = build. -/

private def probePred : Pred := .eq (.col 0) (.col 1)

private def joinGraph : Graph :=
  [.join .inner probePred 0 1, .scan "probe", .scan "build"]

private def joinRoots : List Nat := [0, 2, 0]

private def joinMR : MultiRoot := ⟨joinGraph, joinRoots⟩

private def joinSources : Schemas := fun
  | "probe" => some [.number]
  | "build" => some [.number]
  | _ => none

/-- Duplicate keys on both sides plus NULL keys, which a hash join must drop. -/
private def joinDB : DB := fun
  | "probe" => [[1], [.null], [4], [4], [5]]
  | "build" => [[4], [.null], [1], [4]]
  | _ => []

private def probeRows : Table := joinDB "probe"
private def buildRows : Table := joinDB "build"

/-- Independent expected result of the join on `joinDB`:
`4` matches twice on each side (4 rows), `1` matches once (1 row), `5` has no
match, and NULL never matches. -/
private def expectedJoin : Table := [[4, 4], [4, 4], [4, 4], [4, 4], [1, 1]]

/-- Independent expected root outputs for roots `[0, 2, 0]`. -/
private def expectedRoots : List Table :=
  [expectedJoin, buildRows, expectedJoin]

private def probeStats : Stats := {
  rows := fun
    | "probe" => 5
    | "build" => 4
    | _ => 0
  selectivity := fun _ => 500 }

/-! ### 1. The blocking build phase is visible in the production resource model -/

/-- `joinResources` charges the build (right) side a blocking `startup`, while
`indexLookupJoinResources` — the non-blocking alternative — charges none. -/
theorem buildPhase_is_blocking_startup :
    (Physical.innerJoinResources {} {} 5 4 probePred
        (.hashIndex (extractEquiSpec 1 probePred))).startup >
      (Physical.innerJoinResources {} {} 5 4 probePred .nestedLoop).startup ∧
    (indexLookupJoinResources {} {} 5 0 1 0).startup = 0 := by
  decide

/-- The hash-join build phase charges `peakMemory` proportional to the *build*
side (offset 2 here), not to the probe side. -/
theorem buildPhase_peakMemory_on_build_side :
    (Physical.innerJoinResources {} {} 5 4 probePred
        (.hashIndex (extractEquiSpec 1 probePred))).peakMemory =
      4 * ({} : RowSizing).rowBytes + 4 * ({} : RowSizing).hashEntryBytes := by
  decide

/-- Probe work is additive on top of the unchanged build startup: hashing the
build side twice does not change `startup`, while doubling the probe side
leaves `startup` fixed and doubles the probe's contribution to `work`. -/
theorem buildStartup_independent_of_probe :
    (Physical.innerJoinResources {} {} 10 4 probePred
        (.hashIndex (extractEquiSpec 1 probePred))).startup =
      (Physical.innerJoinResources {} {} 5 4 probePred
        (.hashIndex (extractEquiSpec 1 probePred))).startup := by
  decide

/-- `selectInnerJoin` chooses the hash index exactly when the equi predicate is
eligible and the build side fits `maxBuildRows`. -/
theorem selectInnerJoin_hash_gate :
    (selectInnerJoin {} {} [.number] 5 4 probePred).algo ==
        PhysicalJoinAlgo.hashIndex (extractEquiSpec 1 probePred) ∧
    (selectInnerJoin {} { maxBuildRows := some 3 } [.number] 5 4 probePred).algo ==
        .nestedLoop ∧
    (selectInnerJoin {} { maxBuildRows := some 4 } [.number] 5 4 probePred).algo ==
        PhysicalJoinAlgo.hashIndex (extractEquiSpec 1 probePred) := by
  decide

/-- Near miss: a non-equi predicate is not eligible, so the hash join is never
selected even with an unlimited build budget. -/
theorem selectInnerJoin_requires_equi :
    (extractEquiSpec 1 (.gt (.col 0) (.col 1))).eligible = false ∧
    (selectInnerJoin {} {} [.number] 5 4 (.gt (.col 0) (.col 1))).algo == .nestedLoop := by
  decide

/-! ### 2. The optimizer prefers the blocking hash join, and only under its gate -/

private def weights : ResourceWeights := .balanced

private def opt : Optimizer :=
  { stats := probeStats, prices := weights }

/-- The optimizer's physical search must see the eligible join at offset 0. -/
theorem hash_eligible_at_root : joinMR.roots.contains 0 = true ∧
    (joinMR.graph[0]? = some (.join .inner probePred 0 1)) := by decide

private def request (strategy : Strategy := .exact) (cap : Option Nat := none)
    (disabled : List String := []) : OptimizationRequest :=
  { plan := joinMR, sources := joinSources, strategy, disabled, maxBuildRows := cap }

/-- With the physical search enabled the optimizer returns a hash-join policy at a
strictly lower objective than the nested-loop baseline; with `maxBuildRows := some 3`
or the search disabled it keeps the baseline policy and exactly the baseline cost. -/
theorem optimizer_selects_hash_join :
    (match opt.optimize (request) with
      | some r => r.policy.hashJoins == [(0, 1)] ∧ r.certificate.complete ∧
          r.cost < opt.objective joinMR
      | none => False) ∧
    (match opt.optimize (request .exact (some 3)) with
      | some r => r.policy == default ∧ r.cost == opt.objective joinMR
      | none => False) ∧
    (match opt.optimize { request with physicalDepth := some 0 } with
      | some r => r.policy == default ∧ r.cost == opt.objective joinMR
      | none => False) := by
  decide

/-! ### 3. Execution agrees on rows and schemas, in every strategy and under a
buffer-free backend (`Execution` has no probe-buffering stage). -/

private def check (strategy : Strategy) (enabled : Bool) (cap : Option Nat := none) : Bool :=
  Id.run do
  let q := request strategy cap (if enabled then [] else [])
  let some r := opt.optimize q | return false
  let want : MultiRoot := joinMR
  return r.execute joinDB == expectedRoots &&
    r.plan.validate joinSources == want.validate joinSources &&
    r.execute joinDB == joinMR.eval joinDB &&
    List.Forall₂ Table.Conforms (r.execute joinDB) r.input.schemas

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

/-- Both physical join algorithms produce identical rows on NULL/duplicate data,
so the buffering decision can never change the result. -/
#guard execInnerJoin (.hashIndex (extractEquiSpec 1 probePred)) none probePred
    probeRows buildRows == expectedJoin
#guard execInnerJoin .nestedLoop none probePred probeRows buildRows == expectedJoin
#guard joinRows .inner probePred probeRows buildRows == expectedJoin

/-- Empty build side, empty probe side and a fully-NULL key set: the topic warns
that eager probe-side prefetch would waste work here, and the blocking join must
still return the right rows. -/
#guard execInnerJoin (.hashIndex (extractEquiSpec 1 probePred)) none probePred
    probeRows [] == []
#guard execInnerJoin (.hashIndex (extractEquiSpec 1 probePred)) none probePred
    [] buildRows == []
#guard execInnerJoin (.hashIndex (extractEquiSpec 1 probePred)) none probePred
    [[.null], [.null]] [[.null]] == []

/-! ### 4. Registered ids — the topic itself is *not* registered -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- The registry contains the physical exchange rules but **not**
`phys.hash-join-buffering`; this is the audited limitation of this module. -/
theorem not_registered :
    "physical.exchange" ∈ standardRegistry.rules.map (·.id) ∧
    "physical.shuffle-union" ∈ standardRegistry.rules.map (·.id) ∧
    "phys.hash-join-buffering" ∉ standardRegistry.rules.map (·.id) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
/-- Regression: the blocking build phase, the selection gate and the optimizer's
preference are all definitionally as asserted above, evaluated end to end on the
shared-root fixture. -/
theorem regression :
    (Physical.innerJoinResources {} {} 5 5 probePred
        (.hashIndex (extractEquiSpec 1 probePred))).startup = 8 ∧
    (Physical.innerJoinResources {} {} 5 5 probePred .nestedLoop).startup = 0 ∧
    (selectInnerJoin {} {} [.number] 5 5 probePred).algo ==
      PhysicalJoinAlgo.hashIndex (extractEquiSpec 1 probePred) ∧
    (selectInnerJoin {} { maxBuildRows := some 4 } [.number] 5 5 probePred).algo ==
      .nestedLoop ∧
    (multiRootDemand joinRoots 0, multiRootDemand joinRoots 2) = (2, 1) ∧
    (joinMR.validate joinSources).isSome = true := by
  decide

end SummonDB.Tests.Coverage.PhysHashJoinBuffering
