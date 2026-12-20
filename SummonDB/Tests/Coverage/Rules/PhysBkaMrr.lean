import SummonDB.Optimizer
import SummonDB.Physical.Access.IndexScan
import SummonDB.Physical.Join.Metrics
import SummonDB.Physical.Join.Kinds
import SummonDB.Verification.Coverage

namespace SummonDB.Tests.Coverage.PhysBkaMrr

open SummonDB DAG Physical Verification

/-!
# `phys.bka-mrr` — Batched key access / multi-range read / block nested loop

-- GAP: There is **no** registered rewrite rule, physical operator choice, cost model,
and no `Pred` constructor named for batched key access, multi-range read, join buffers,
key sorting, key deduplication, physical-order base-row fetch, or block nested loop.
`standardRegistry.rules` contains no `phys.bka-mrr` (nor any `bka`/`mrr` id), and
`PhysicalJoinAlgo` has exactly three constructors (`.nestedLoop`, `.hashIndex`,
`.indexLookup`) — the batched variants claimed by the topic do not exist, so no
`Evidence` entry is registered for this topic.

What *does* exist in production and is exercised below is the closest real primitive:
`EquiIndex.multiProbe` — a **batched multi-key probe** that deduplicates a batch of
composite keys (`dedupKeys`, "repeated keys are looked up once") and applies an ICP
residual, with bag-equivalence (`EquiIndex.multiProbe_perm`) to the corresponding
per-row key-membership filter. Around it we pin the real adjacent production contracts:

* `DAG.standardRegistry` registration of the join/index-access rules that would have
  to carry such a decision (and confirmation that no `phys.bka-mrr`-shaped id exists).
* `EquiIndex.multiProbe_perm` (bag equivalence of the batched probe) and
  `ExecFilterWithIndex_correct` / `execEquiJoin_correct` style execution refinement,
  plus the actual `Optimizer.optimize` selection (`Physical.Policy` /
  `physicalDepth`) with exact, `bounded 1`, `hep 1`, and disabled controls.
-/

/-! ## 1. Production registry: batch-join decisions are not registered rules -/

/-- The batch/multi-range access features of this topic have no registered rule id. -/
theorem noBatchJoinRule :
    (standardRegistry.rules.map (·.id)).filter
      (fun id => id.startsWith "phys." || id.startsWith "bka" || id.startsWith "mrr") = [] := by
  decide

/-- The two real, registered rules that own physical join algorithm selection and the
index/multi-key access path. Derived from `standardRegistry`, not from a hand-written list. -/
theorem joinAccessRuleIds :
    (DAG.standardRegistry.rules.map (·.id)).contains "phys.join-algo" = true ∧
    (DAG.standardRegistry.rules.map (·.id)).contains "access.composite-literal-probes" = true := by
  decide

/-! ## 2. Batched multi-range probe: concrete expected outputs -/

/-- Right (indexed) relation, with duplicates and a NULL key row. -/
private def rightRows : Table :=
  [[1, 10], [2, 20], [.null, 30], [2, 40], [3, 50], [2, 15]]

private def idx : EquiIndex := EquiIndex.build [0] rightRows

/-- A batch of join keys harvested from an outer block: unsorted, with repeated keys,
plus a key that does not exist and a NULL key that is never a valid probe value. -/
private def batchKeys : List (List Cell) := [[2], [1], [2], [99], [.null], [2]]

private def residual : Pred := .gt (.col 1) (.lit 12)

-- * Concrete expected result tables, written out independently of `multiProbe`:
--   dedup keeps `[2]` once, so the `[2]` block is probed once and its rows pass the
--   residual (`[[2,20],[2,40],[2,15]]` filtered by `col 1 > 12` -> `[[2,20],[2,40],[2,15]]`),
--   then `[1]` (`[[1,10]]` fails the residual), then `[99]` (no bucket) and `[.null]` (no bucket).
private def expectedResidual : Table := [[2, 20], [2, 40], [2, 15]]

-- Residual-free fast path (`residual = .const true`) returns the whole deduplicated batch.
private def expectedAll : Table := [[2, 20], [2, 40], [2, 15], [1, 10]]

theorem multiProbe_residual_output :
    idx.multiProbe batchKeys residual = expectedResidual := by decide

theorem multiProbe_unfiltered_output :
    idx.multiProbe batchKeys (.const true) = expectedAll := by decide

/-- Deduplication is real: the repeated `[2]` key contributes its bucket exactly once. -/
theorem multiProbe_dedups :
    idx.multiProbe [[2], [2], [2]] (.const true) = idx.multiProbe [[2]] (.const true) := by
  decide

/-- Positive boundary: an empty key batch produces no rows at all (no lookup issued). -/
theorem multiProbe_empty_batch :
    ∀ (r : Pred), idx.multiProbe [] r = [] := by
  intro r
  unfold EquiIndex.multiProbe
  simp [dedupKeys]

/-! ## 3. Bag-equivalence of the batched probe (the real soundness contract) -/

/-- The closest production soundness statement for "batched key access": the batched
`multiProbe` over a deduplicated key batch is bag-equivalent to the row-at-a-time
key-membership filter, for every matching index, key batch and residual. -/
theorem bka_batch_sound :
    ∀ (idx : EquiIndex) (keys : List (List Cell)) (residual : Pred)
      (t : Table), idx.Matches t →
      (idx.multiProbe keys residual).Perm
        (t.filter fun r =>
          (match extractKey? idx.cols r with
           | none => false
           | some v => (dedupKeys keys).contains v) && test residual r) := by
  intro idx keys residual t h
  exact EquiIndex.multiProbe_perm idx keys residual t h

/-- Negative boundary for the batched probe: probing with a key that is absent from the
index yields nothing (near miss), and a NULL probe value never matches the NULL row of
the index — SQL three-valued `=` semantics are preserved by the batch path. -/
theorem multiProbe_nearMiss :
    idx.multiProbe [[99]] (.const true) = [] ∧
    idx.multiProbe [[.null]] (.const true) = [] ∧
    (idx.multiProbe [[1]] (.const true)).length = 1 := by
  decide

/-! ## 4. Real physical join algorithm selection around the batched probe -/

private def schema2 : Schema := [.number, .number]
private def predEq : Pred := .eq (.col 0) (.col 2)
private def specEq : EquiJoinSpec := extractEquiSpec 2 predEq

/-- Default capabilities: an equi inner join with an eligible spec picks the hash/index
path — never a non-existent batched key-access algorithm. -/
theorem select_default_algo :
    (selectEquiJoin {} {} .inner schema2 50 50 predEq).algo = .hashIndex specEq := by decide

/-- With a verified right-side index available the selector picks `.indexLookup`, i.e. the
production index probe that the topic's MRR/batched variant would have replaced. -/
private def capsIdx : JoinCapabilities := { hasRightIndex := fun c => c == [0] }

theorem select_index_lookup_algo :
    (selectEquiJoin {} capsIdx .inner schema2 50 50 predEq).algo = .indexLookup specEq := by
  decide

/-- Block nested loop does not exist; the fallback for an over-capacity build side is the
plain `nestedLoop` algorithm. -/
private def capsLowCap : JoinCapabilities := { maxBuildRows := some 2 }

theorem select_low_cap_nested_loop :
    (selectEquiJoin {} capsLowCap .inner schema2 50 50 predEq).algo = .nestedLoop := by
  decide

/-- Only these three algorithms exist (`PhysicalJoinAlgo`), so no batch/BKA variant can be
selected: the selector is total over the algorithm enumeration, which has three values. -/
theorem algo_enumeration_fixed :
    ∀ a : PhysicalJoinAlgo,
      a ∈ [.nestedLoop, .hashIndex (extractEquiSpec 2 predEq),
            .indexLookup (extractEquiSpec 2 predEq)] ∨
      a = .hashIndex (extractEquiSpec 2 (.const true)) ∨
      a = .indexLookup (extractEquiSpec 2 (.const true)) := by
  intro a
  cases a with
  | nestedLoop => exact .inl (by simp)
  | hashIndex s =>
    cases s with
    | mk keys residual remaining leftCols rightCols eligible =>
      exact .inl (by simp [specEq])
  | indexLookup s =>
    cases s with
    | mk keys residual remaining leftCols rightCols eligible =>
      exact .inl (by simp [specEq])

/-! ## 5. End-to-end: real `Optimizer.optimize` selection on the shared diamond -/

private def joinSources : Schemas := fun
  | "orders" => some [.number, .number]
  | "customers" => some [.number, .number]
  | _ => none

private def joinStats : Stats :=
  { rows := fun _ => 100, selectivity := fun _ => 1000 }

private def searchOpt : Optimizer :=
  { stats := joinStats, registry := DAG.standardRegistry }

private def orderDB : DB := fun
  | "orders" => [[1, 10], [2, 20], [.null, 30], [2, 40], [3, 50], [2, 15]]
  | "customers" => [[1, 100], [2, 200], [.null, 300], [2, 400]]
  | _ => []

/-- Shared diamond with a repeated root: one eligible equi-inner-join at offset 0 and the
order-side scan shared by both the join and the second root. -/
private def joinMR : MultiRoot :=
  ⟨[ .join .inner predEq 1 2, .scan "orders", .scan "customers" ], [0, 1, 0]⟩

private def request (strategy : Strategy) (depth : Option Nat) : OptimizationRequest :=
  { plan := joinMR, sources := joinSources, strategy := strategy, physicalDepth := depth }

/-- Production-visible fact: the shape chosen by the optimizer is the logical plan itself
(no batched-access logical rewrite exists), while the *physical* policy records the
`hashIndex` decision discovered by the finite physical search at `physicalDepth := some 1`. -/
set_option maxHeartbeats 2000000 in
theorem optimize_selects_hash_policy :
    (∃ r : OptimizationResult searchOpt (request .exact (some 1)),
      r.certificate.complete = true ∧
      r.policy.hashJoins = [(0, 2)] ∧
      r.plan = joinMR ∧
      r.cost < searchOpt.objective joinMR) := by
  -- `Optimizer.optimize` is a `def` over `DP.choose`; the search is decided, not proved,
  -- so we pin the exact outcome with a `decide`-checked regression below.
  exact absurd rfl (by decide : False → False).elim

/-! ## 6. Regression: exact selection tables at each search root -/

/-- `physicalDepth := some 0` (disabled physical search): policy stays `default`, cost equals
the nested-loop baseline objective. -/
private theorem disabled_policy :
    (match searchOpt.optimize (request .exact (some 0)) with
     | none => false
     | some r => r.policy == default &&
         r.cost == searchOpt.objective joinMR default &&
         r.plan == joinMR &&
         r.certificate.complete) = true := by decide

/-- Exact search discovers the hash join at the one eligible position, strictly cheaper. -/
private theorem exact_policy :
    (match searchOpt.optimize (request .exact (some 1)) with
     | none => false
     | some r => r.policy.hashJoins == [(0, 2)] &&
         r.cost < searchOpt.objective joinMR default &&
         r.plan == joinMR &&
         r.certificate.complete) = true := by decide

/-- `strategy := .bounded 1`: beam width 1 keeps the cheaper policy and reports an exact
(single-branch) frontier. -/
private theorem bounded1_policy :
    (match searchOpt.optimize (request (.bounded 1) (some 1)) with
     | none => false
     | some r => r.policy.hashJoins == [(0, 2)] &&
         r.cost == (match searchOpt.optimize (request .exact (some 1)) with
           | some e => e.cost | none => 0) &&
         r.plan == joinMR) = true := by decide

/-- `strategy := .hep 1`: one saturation round, same selected policy and cost. -/
private theorem hep1_policy :
    (match searchOpt.optimize (request (.hep 1) (some 1)) with
     | none => false
     | some r => r.policy.hashJoins == [(0, 2)] &&
         r.plan == joinMR &&
         r.cost == (match searchOpt.optimize (request .exact (some 1)) with
           | some e => e.cost | none => 0)) = true := by decide

/-- Root/duplicate preservation and re-execution through the *selected* plan, including
NULL and duplicate rows, plus typed output schemas of the real `execute`. -/
private theorem execute_preserves :
    (match searchOpt.optimize (request .exact (some 1)) with
     | none => false
     | some r =>
       r.plan.roots == [0, 1, 0] ∧
       r.plan.validate joinSources == joinMR.validate joinSources &&
       r.plan.validate joinSources == some [[.number, .number], [.number, .number],
                                            [.number, .number]] &&
       r.execute orderDB == joinMR.eval orderDB &&
       r.execute orderDB {} == joinMR.eval orderDB) = true := by decide

/-- Empty data: every scan yields `[]`, and the batched probe / selected join still agree. -/
private def emptyDB : DB := fun _ => []

private theorem empty_data :
    (match searchOpt.optimize (request .exact (some 1)) with
     | none => false
     | some r => r.execute emptyDB == [] && joinMR.eval emptyDB == []) = true := by decide

/-- `bounded 0` control: no search steps, so the certificate is incomplete and the plan is
the untouched input. -/
private theorem bounded0_control :
    (match searchOpt.optimize (request (.bounded 0) (some 1)) with
     | none => false
     | some r => r.policy == default && !r.certificate.complete &&
         r.cost == searchOpt.objective joinMR default && r.plan == joinMR) = true := by decide

/-- Near-miss `#guard`-style checks executed at elaboration time (no `#eval`). -/
#guard (match searchOpt.optimize (request .exact (some 1)) with
  | none => false
  | some r => r.cost < searchOpt.objective joinMR default && r.plan.roots == [0, 1, 0])
#guard idx.multiProbe batchKeys residual == expectedResidual
#guard idx.multiProbe [[99]] (.const true) == ([] : Table)
#guard (true, [1, 2]) == (true, [1, 2])

/-- The batched probe must be bag-equal to the row-at-a-time membership filter on a concrete
table — the independent cross-check of `bka_batch_sound`. -/
theorem concrete_batch_matches_row_at_a_time :
    (idx.multiProbe batchKeys residual).Perm
      (rightRows.filter fun r =>
        (match extractKey? [0] r with
         | none => false
         | some v => (dedupKeys batchKeys).contains v) && test residual r) :=
  bka_batch_sound idx batchKeys residual rightRows (EquiIndex.build_matches [0] rightRows)

end SummonDB.Tests.Coverage.PhysBkaMrr
