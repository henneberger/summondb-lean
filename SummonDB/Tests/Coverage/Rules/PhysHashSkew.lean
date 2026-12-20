import SummonDB.Optimizer
import SummonDB.Physical.Join.Kinds
import SummonDB.Verification.Coverage

/-!
# Contract test for hash-join bucket handling on skewed probe keys

-- GAP: the catalog topic `phys.hash-skew` has NO production implementation. No registered
-- rule, optimizer branch or execution path keeps the inner tuples for the outer side's
-- most common values in a dedicated in-memory skew bucket: `standardRegistry` contains no
-- such rule id, and neither `SummonDB.Physical.Adaptive` (broadcast / dense-slot /
-- right-semi offers), `SummonDB.Physical.HashIndex`, `SummonDB.Physical.EquiIndex` nor
-- `SummonDB.Physical.execEquiJoin` reserves a bucket for the outer side's most common
-- values. Because that scope is unsupported, no `Evidence` is emitted for this topic.

This file therefore pins the contract on the closest REAL production primitive a skew
bucket would have to preserve: the hash-index probe path over build buckets, i.e.
`EquiIndex.build` → `EquiIndex.lookup` / `EquiIndex.containsKey` /
`EquiIndex.memoProbeInnerWithMetrics` / `EquiIndex.domainFilter` → `execEquiJoin` on
`HashIndex`.

The probe side is exactly the shape a skew heuristic keys on — one hot value repeated many
times, one cold value, NULL probe keys, and duplicate build rows. Audited on that shape:

* `phys.memoize` claims `memoProbeInnerWithMetrics` reuses `idx.lookup k` across repeated
  outer keys. Its counters are checked: one cache miss per distinct non-null probe key,
  every later probe of that key a hit, NULL probe keys counted as skipped only, one build
  bucket per distinct non-null build key, and the hot bucket keeping both of its rows;
* skew handling must not change the rows: the hot key keeps its full multiplicity, NULL
  probe keys never match, and the memoized output equals the baseline `joinRows`;
* `phys.runtime-filter` on the same index may drop only keys the build side cannot match,
  and must leave the inner and semi join results untouched;
* `execEquiJoin` agrees with `joinRows` for every join kind and algorithm, with and
  without a prebuilt index, so an equivalent skew path cannot drift;
* `Optimizer.optimize` keeps the baseline logical plan at exactly the baseline cost with
  identical per-root rows under exact, bounded 1 and HEP 1, and preserves root count,
  root order, duplicate roots and each root's schema.

The final section states the law an actual implementation would owe: after splitting the
probe side into a hot bucket and a cold bucket, replicating the build side per bucket must
leave the result `BagEq` to the flat join, including the hot key's multiplicity.
-/

namespace SummonDB.Tests.Coverage.PhysHashSkew
open DAG SummonDB.Physical Verification

/-! ## 1. The production build-bucket contract on a skewed probe side -/

/-- Inner join on `col 0 = col 1`, the shape `extractEquiSpec 1` decomposes. -/
private def key : Pred := .eq (.col 0) (.col 1)

/-- The equi-join specification the production hash path derives for width-1 left inputs. -/
private def spec : EquiJoinSpec := extractEquiSpec 1 key

/-- Skewed probe side: the hot key `7` appears three times, a cold key once, and a NULL
    key twice (NULL keys never match an equi-join). -/
private def hotProbe : Table := [[7], [7], [3], [7], [.null], [.null]]

/-- Build side with two duplicate rows for the hot key, one for the cold key, and a
    NULL-key row that is invisible to every probe. -/
private def build : Table := [[7], [.null], [7], [3], [.null]]

private def db : DB := fun name =>
  if name == "left" then hotProbe else build

/-- The exact inner-join result: three hot probes times two hot build rows, plus the cold
    pair. A skew plan must keep every one of these rows, in this order. -/
private def expectedJoin : Table :=
  [[7, 7], [7, 7], [7, 7], [7, 7], [7, 7], [7, 7], [3, 3]]

/-- Distinct non-null probe keys whose bucket the memo cache can reuse. -/
private def distinctKeys : Nat := 2

/-- NULL probe keys inside `hotProbe`. -/
private def nullProbes : Nat := 2

/-- The skewed inputs are well typed for width-1 rows and reach the two scans unchanged. -/
theorem skewed_rows_well_typed :
    hotProbe.all (fun r => r.length == 1) = true ∧
    build.all (fun r => r.length == 1) = true ∧
    db "left" = hotProbe ∧ db "right" = build := by
  decide

/-- `phys.memoize` contract on the skew shape: one cache miss per distinct non-null probe
    key, later probes of the same key are hits, NULL probe keys are only counted as
    skipped, and the hot bucket retains both build rows. -/
theorem memo_metrics_for_hot_key :
    (EquiIndex.build [0] build).memoProbeInnerWithMetrics spec hotProbe
      |>.2.cacheMisses = distinctKeys ∧
    (EquiIndex.build [0] build).memoProbeInnerWithMetrics spec hotProbe
      |>.2.cacheHits = hotProbe.length - distinctKeys - nullProbes ∧
    (EquiIndex.build [0] build).memoProbeInnerWithMetrics spec hotProbe
      |>.2.nullKeysSkipped = nullProbes ∧
    (EquiIndex.build [0] build).bucketCount = 3 ∧
    (EquiIndex.build [0] build).lookup [.num 7] = [[7], [7]] ∧
    (EquiIndex.build [0] build).lookup [.num 9] = [] ∧
    (EquiIndex.build [0] build).containsKey [.num 7] = true ∧
    (EquiIndex.build [0] build).containsKey [.num 9] = false := by
  decide

/-- The production memo probe returns exactly the baseline join, in baseline order, so a
    skew bucket cannot be justified by changing the emitted rows. -/
theorem memo_probe_preserves_hot_key :
    (EquiIndex.build [0] build).memoProbeInnerWithMetrics spec hotProbe |>.1 =
      joinRows .inner key hotProbe build := by
  rw [EquiIndex.memoProbeInnerWithMetrics_fst]
  exact EquiIndex.probeInner_extract_eq_joinRows (EquiIndex.build [0] build) 1 key hotProbe
    build rfl (EquiIndex.build_matches [0] build) (fun a _ => rfl)

/-- Skew handling aside, the probe must emit the full multiplicity of the hot key and must
    never match the NULL probe rows. -/
theorem no_row_lost_on_hot_key :
    joinRows .inner key hotProbe build = expectedJoin ∧
    (joinRows .inner key hotProbe build).length = 7 ∧
    (joinRows .inner key hotProbe build).count [7, 7] = 6 ∧
    (joinRows .inner key hotProbe build).count [3, 3] = 1 ∧
    (joinRows .inner key hotProbe build).any (fun r => r.contains .null) = false ∧
    (joinRows .inner key hotProbe build).eraseDups.length = 2 := by
  decide

/-- `phys.runtime-filter`: the build-key domain pre-filter drops only unmatched probe keys
    (the cold key and both NULL keys) and leaves the inner and semi joins unchanged. -/
theorem domain_filter_on_skew :
    (EquiIndex.build [0] build).domainFilter spec.leftCols hotProbe = [[7], [7], [7]] ∧
    joinRows .inner key ((EquiIndex.build [0] build).domainFilter spec.leftCols hotProbe) build =
      expectedJoin ∧
    joinRows .semi key ((EquiIndex.build [0] build).domainFilter spec.leftCols hotProbe) build =
      joinRows .semi key hotProbe build := by
  decide

/-- Empty probe side and empty build side are the two boundaries of the same shape. -/
theorem empty_boundaries :
    joinRows .inner key [] build = [] ∧
    joinRows .inner key hotProbe [] = [] ∧
    (EquiIndex.build [0] ([] : Table)).bucketCount = 0 ∧
    (EquiIndex.build [0] build).memoProbeInnerWithMetrics spec [] |>.1 = [] := by
  decide

/-- `phys.memoize-antijoin` on the same skewed shape: the anti probe keeps the NULL probe
    rows and leaves exactly the keys that have no non-null match. -/
theorem anti_probe_skew_shape :
    (EquiIndex.build [0] build).memoProbeAntiWithMetrics spec hotProbe |>.1 =
      [[3], [.null], [.null]] ∧
    (EquiIndex.build [0] build).memoProbeAntiWithMetrics spec hotProbe
      |>.2.nullKeysSkipped = nullProbes ∧
    joinRows .anti key hotProbe build = [[3], [.null], [.null]] := by
  decide

/-- No hash-index fast path may disagree with `joinRows` on the skewed inputs, for any join
    kind and any physical algorithm, with or without a prebuilt index. -/
private def algoList : List PhysicalJoinAlgo :=
  [.nestedLoop, .hashIndex spec, .indexLookup spec]

private def prebuilt : Option EquiIndex := some (EquiIndex.build [0] build)

theorem exec_equi_join_matches_join_rows :
    ∀ (kind : JoinKind) (algo : PhysicalJoinAlgo), algo ∈ algoList →
      ∀ (pre : Option EquiIndex), pre = prebuilt →
        execEquiJoin kind algo pre key hotProbe build =
          joinRows kind key hotProbe build := by
  intro kind algo ha pre hpre
  refine execEquiJoin_correct kind 1 key hotProbe build pre ?_ algo ?_
  · intro idx hidx
    rw [hpre] at hidx
    injection hidx with hidx
    subst hidx
    exact EquiIndex.build_matches [0] build
  · simpa [algoList] using ha

/-! ## 2. Optimization leaves the skewed plan alone, with unchanged cost and schemas -/

private def opt : Optimizer :=
  { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 } }

/-- Skewed planning shape: a filter above the equi-join, a repeated root, and both shared
    consumers of the join output. -/
private def input : MultiRoot :=
  ⟨[.filter (.gt (.col 0) (.lit 0)), .join .inner key 0 1, .scan "left", .scan "right"],
    [0, 2, 0]⟩

/-- Independent explicit expected tables, one per root of `input`. -/
private def expectedRoots : List Table :=
  [joinRows .inner key hotProbe build, build, joinRows .inner key hotProbe build]

private def sources : Schemas := fun _ => some [.number]

/-- The identical request with the skew rule id disabled, to exercise the disabled path. -/
private def request (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := input, sources, strategy,
    disabled := if enabled then [] else ["phys.hash-skew"] }

/-- The plan is typed exactly as the source schemas demand: the inner-join output has width
    two while the shared scan root stays width one, and the duplicated root keeps both of
    its occurrences. -/
theorem input_typed :
    input.validate sources =
      some [[.number, .number], [.number], [.number, .number]] ∧
    input.roots = [0, 2, 0] ∧
    input.roots.length = 3 ∧
    input.roots.count 0 = 2 := by
  decide

private def accepted (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := opt.optimize (request strategy enabled) | return false
  let baseline := opt.objective input
  -- No skew-bucket rule exists, so the optimizer must leave the plan alone and price it
  -- exactly as the baseline under every strategy.
  return r.plan == input &&
    r.cost == baseline &&
    r.execute db == expectedRoots &&
    r.plan.roots == input.roots &&
    r.plan.roots.length == 3 &&
    r.plan.validate sources == input.validate sources

#guard accepted .exact true
#guard accepted (.bounded 1) true
#guard accepted (.hep 1) true
#guard accepted .exact false

/-- Independent concrete regression on the exact request: per-root expected tables, the
    memo counters, and the hot bucket's build rows. -/
theorem regression :
    input.validate sources = some [[.number, .number], [.number], [.number, .number]] ∧
    expectedRoots = [expectedJoin, build, expectedJoin] ∧
    (EquiIndex.build [0] build).memoProbeInnerWithMetrics spec hotProbe
      |>.2.cacheHits + (EquiIndex.build [0] build).memoProbeInnerWithMetrics spec hotProbe
        |>.2.cacheMisses = hotProbe.length - nullProbes ∧
    (EquiIndex.build [0] build).lookup [.num 7] = [[7], [7]] ∧
    joinRows .inner key hotProbe build = expectedJoin := by
  decide

/-! ## 3. Law an actual skew-bucket implementation would have to satisfy -/

/-- Every partition of the probe side — with the build side replicated per bucket exactly
    as a skew-bucket plan replicates it — stays `BagEq` to the flat join. -/
theorem skew_partition_bag_equivalent (l r : Table) (bs : List Table)
    (hpart : BagEq bs.flatten l) :
    BagEq (bs.flatMap fun b => joinRows .inner key b r none)
           (joinRows .inner key l r none) :=
  joinRows_inner_skew_salt key l r bs hpart

/-- Concrete split of the probe table into a "hot" bucket holding the most common value
    `7` and a "cold" bucket with the remaining probes, including the NULL keys. -/
private def hotBucket : Table := [[7], [7], [7]]
private def coldBucket : Table := [[3], [.null], [.null]]

theorem hot_bucket_membership :
    ([hotBucket, coldBucket] : List Table).flatten = hotProbe ∧
    hotBucket.length = 3 ∧ coldBucket.length = 3 ∧
    hotBucket.all (fun r => r == [7]) = true := by
  decide

theorem hot_cold_split_preserves_join :
    BagEq (joinRows .inner key hotBucket build ++ joinRows .inner key coldBucket build)
           expectedJoin := by
  have hsplit : (([hotBucket, coldBucket] : List Table).flatten = hotProbe) := by decide
  have h := joinRows_inner_skew_salt key hotProbe build [hotBucket, coldBucket]
    (by rw [hsplit]; exact BagEq.refl _)
  have hleft : ([hotBucket, coldBucket] : List Table).flatMap
      (fun b => joinRows .inner key b build none) =
        joinRows .inner key hotBucket build ++ joinRows .inner key coldBucket build := by
    simp
  rw [hleft, no_row_lost_on_hot_key.1] at h
  exact h

end SummonDB.Tests.Coverage.PhysHashSkew
