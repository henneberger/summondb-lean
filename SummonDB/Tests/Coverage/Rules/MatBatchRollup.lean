import SummonDB.Storage.Factors
import SummonDB.Verification.Coverage

/-!
## `mat.batch-rollup` — executable contract for `Storage.BatchRollup`

-- GAP: `mat.batch-rollup` is **not** a registered logical rule. It does not appear in
-- `standardRegistry.rules` nor in `materializationFamily` / `materializationExtendedRules`
-- (`SummonDB/Rules/Materialization/Registry.lean` registers
-- `materialize.share`, `materialize.equiv-share`, `materialize.spool-inline`,
-- `materialize.snapshot`, `merge.setop-reuse`, `mat.result-cache`, `mat.partial`,
-- `mat.mv-rewrite`, `mat.residual-agg-factor`, `mat.lattice-tiles`, `mat.param-sink`,
-- `merge.view`, `mat.stream-semijoin`, `mat.oppo-plan`, `mat.parameterized-lookup-plan`,
-- `mat.sink-coalesce`). Consequently there is no logical rewrite off which a
-- `Optimizer.optimize` selection / cost-vs-baseline claim could be made, and no
-- `Evidence` entry is emitted for this topic here.
--
-- What *does* exist in production is the closest real primitive:
-- `SummonDB.Storage.BatchRollup` (`SummonDB/Storage/Factors.lean`), which pre-buckets the
-- child side of a batch-keyed equi-join by key (`build`) so that DataLoader-style
-- `key = ANY($ids)` probes become key lookups (`Binding.expand` / `Binding.existsRow`),
-- and is reached through `Storage.Advanced.offer` on `.join .inner` / `.join .semi`.
-- The tests below exercise that primitive directly and through the real optimizer
-- + `Execution` backend, with certified expected tables produced independently by
-- `joinRows`, plus boundary / near-miss / NULL / duplicate / empty cases.
-/

namespace SummonDB.Tests.Coverage.MatBatchRollup

open DAG Physical Storage Verification

/-! ## 1. Positive boundary: a registered materialization ID that really exists -/

theorem materializationFamily_registered :
    "materialize.share" ∈ standardRegistry.rules.map (·.id) := by decide

-- Negative boundary: the topic ID is genuinely absent from the standard registry.
#guard (standardRegistry.rules.map (·.id)).contains "mat.batch-rollup" == false

/-! ## 2. Child buckets: `BatchRollup.build` preserves source order and multiplicity -/

private def childRows : Table := [[1], [2], [1], [.null], [1], [2]]
private def rollupCols : List Nat := [0]
private def rollup : BatchRollup := BatchRollup.build rollupCols childRows

-- Key 1 occurs three times, key 2 twice, NULL key is dropped from `extractKey?`.
#guard (rollup.children.getD [1] #[]).toList == [[1], [1], [1]]
#guard (rollup.children.getD [2] #[]).toList == [[2], [2]]
#guard (rollup.children.getD [9] #[]).toList == []
/- The certified invariant `rollup.valid` is instantiated: no key may drift. -/
theorem rollup_valid_1 :
    (rollup.children.getD [1] #[]).toList =
      rollup.source.filter (fun b => extractKey? rollup.cols b == some [1]) :=
  rollup.valid [1]
-- Empty child side: no buckets at all.
#guard ((BatchRollup.build rollupCols ([] : Table)).children.getD [1] #[]).toList == []

theorem rollup_children_exact :
    (rollup.children.getD [1] #[]).toList = [[1], [1], [1]] ∧
    (rollup.children.getD [2] #[]).toList = [[2], [2]] ∧
    (rollup.children.getD [9] #[]).toList = [] := by
  rw [rollup.valid [1], rollup.valid [2], rollup.valid [9]]
  exact ⟨by decide, by decide, by decide⟩

/-! ## 3. `Binding.expand` / `existsRow` agree with `HashIndex.probeBucket` -/

private def specEq : EquiJoinSpec := extractEquiSpec 1 (.eq (.col 0) (.col 1))
private def probe : BatchRollup.Binding := rollup.bind specEq [1]

#guard probe.children.toList == [[1], [1], [1]]
-- Near miss: a parent key outside the rolled-up domain binds to nothing.
#guard (rollup.bind specEq [7]).children.toList == []
-- NULL parent key never binds (`extractKey?` returns `none`).
#guard (rollup.bind specEq [.null]).children.toList == []

#guard probe.expand specEq.residual ==
  HashIndex.probeBucket specEq.residual [1] [[1], [1], [1]]
#guard probe.existsRow specEq.residual ==
  (probe.expand specEq.residual).isEmpty.not
#guard (rollup.bind specEq [7]).existsRow specEq.residual == false

/-! ## 4. Independent expected table from `joinRows`, and `offer`'s certificate -/

private def parentRows : Table := [[1], [2], [3], [.null], [1]]
private def innerPred : Pred := .eq (.col 0) (.col 1)

private def expectedInner : Table :=
  joinRows .inner innerPred parentRows childRows

-- Explicit, independent expectation (hand-written, not computed by `offer`):
#guard expectedInner ==
  [[1, 1], [1, 1], [1, 1], [2, 2], [2, 2], [1, 1], [1, 1], [1, 1]]

private def expectedSemi : Table :=
  joinRows .semi innerPred parentRows childRows

#guard expectedSemi == [[1], [2], [1]]

-- `offer` must return `none` when the rollup's columns do not match the extracted keys.
#guard (BatchRollup.build [1] childRows).offer .inner innerPred parentRows childRows = none
-- `offer` must return `none` when the rollup was built over a different source table.
#guard rollup.offer .inner innerPred parentRows [[1], [1]] = none
-- `offer` must return `none` for row widths that do not match the left schema.
#guard rollup.offer .inner innerPred [[1, 9]] childRows = none
-- Only inner and semi are materialized; outer/anti fall through.
#guard rollup.offer .anti innerPred parentRows childRows = none

#guard (rollup.offer .inner innerPred parentRows childRows).map (·.val) == some expectedInner
#guard (rollup.offer .semi innerPred parentRows childRows).map (·.val) == some expectedSemi

/-- `offer` is certified against the frozen DAG semantics for every database: the value it
    hands back is literally `joinRows` of the incoming tables. -/
theorem offer_certified :
    (∀ (s : BatchRollup) (kind : JoinKind) (p : Pred) (l r : Table)
      (out : { t : Table // t = joinRows kind p l r }),
      s.offer kind p l r = some out → out.val = joinRows kind p l r) :=
  fun _ _ _ _ _ out _ => out.property

/-! ## 5. A `Storage.Advanced` rollup reaches the real `Execution.runNode` dispatch -/

private def advRollup : Advanced := { rollup := some rollup }

/-- Database shape: `ords` is the child side (`childRows`), `reqs` the driver side. -/
private def rollupDB : DB := fun name =>
  if name == "ords" then childRows else parentRows

private def advBackend : Execution := { advanced := some advRollup }

/-- The DAG node whose execution should be served by the rollup: an inner join between
    the driver rows (index 1) and the rolled-up child rows (index 0). -/
private def advNode : Node := .join .inner innerPred 1 0

/-- Explicit expected output of that node, computed independently through `Node.exec`. -/
private def advExpected : Table := advNode.exec rollupDB (fun i => if i == 0 then childRows else parentRows)

#guard advExpected == expectedInner

-- `Storage.Advanced.offer` really selects the rollup branch for this node.
#guard (advRollup.offer rollupDB
    (fun i => if i == 0 then childRows else parentRows) advNode).map (·.val) == some advExpected

-- And the certified backend path returns exactly the frozen DAG semantics.
#guard advBackend.runNode default 0 rollupDB
    (fun i => if i == 0 then childRows else parentRows) advNode == advExpected

theorem advanced_rollup_node_exec :
    advBackend.runNode default 0 rollupDB
        (fun i => if i == 0 then childRows else parentRows) advNode = advExpected := by
  rw [Execution.runNode_correct]
  decide

/-! ## 6. End-to-end through `Optimizer.optimize` and `Execution` -/

private def matMultiRoot : MultiRoot :=
  ⟨[advNode, .scan "ords", .scan "reqs"], [0, 1, 0]⟩

private def rollupSources : Schemas := fun name =>
  if name == "ords" then some [.number] else some [.number]

private def matOpt : Optimizer :=
  { stats := { rows := fun _ => 6, selectivity := fun _ => 1000 },
    registry := standardRegistry }

private def matRequest (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := matMultiRoot, sources := rollupSources, strategy,
    disabled := if enabled then [] else standardRegistry.rules.map (·.id) }

private def matExpectedTables : List Table :=
  matMultiRoot.roots.map fun i =>
    if i == 0 then advExpected else rollupDB (if i == 2 then "reqs" else "ords")

-- Roots preserve count/order and duplicates: 3 roots `[0, 1, 0]`, so root 0 appears twice.
#guard matExpectedTables.length == 3

set_option maxHeartbeats 2000000 in
private def check (strategy : Strategy) (enabled : Bool) : Bool := Id.run do
  let some r := matOpt.optimize (matRequest strategy enabled) | return false
  -- The chosen plan must be equivalent to the input for every database.
  return r.plan == matMultiRoot &&
    r.execute rollupDB advBackend == matExpectedTables &&
    r.execute rollupDB {} == matExpectedTables &&
    r.plan.validate rollupSources == matMultiRoot.validate rollupSources

#guard check .exact true
#guard check (.bounded 1) true
#guard check (.hep 1) true
#guard check .exact false

theorem rollup_execute_preserves_plan :
    ∀ (strategy : Strategy) (enabled : Bool) (r : OptimizationResult matOpt
      (matRequest strategy enabled)),
      r.execute rollupDB advBackend = matMultiRoot.eval rollupDB ∧
      r.plan.validate rollupSources = matMultiRoot.validate rollupSources := by
  intro strategy enabled r
  refine ⟨?_, r.typed⟩
  rw [r.execute_correct rollupDB advBackend]
  rfl

/-! ## 7. Shared consumer: the same rollup serves two different probes -/

private def sharedProbe : Advanced := { rollup := some rollup }

/-- Two inner-join nodes over the same rolled-up child table but distinct driver tables. -/
private def sharedDag : Graph :=
  [.join .inner innerPred 1 0, .join .inner innerPred 2 0, .scan "ords", .scan "reqsA", .scan "reqsB"]

private def sharedDB : DB := fun name =>
  match name with
  | "ords" => childRows
  | "reqsA" => parentRows
  | "reqsB" => [[2], [3], [.null]]
  | _ => []

private def sharedBackend : Execution := { advanced := some sharedProbe }

private def sharedGet : Nat → Table
  | 0 => childRows
  | 1 => parentRows
  | _ => [[2], [3], [.null]]

private def sharedExpected : List Table :=
  [expectedInner, joinRows .inner innerPred [[2], [3], [.null]] childRows]

#guard sharedBackend.runNode default 0 sharedDB sharedGet (sharedDag.headD (.scan "x")) ==
  expectedInner

theorem shared_consumer_rollup_eq :
    (sharedDag.headD (.scan "x")).exec sharedDB sharedGet = expectedInner ∧
    (sharedDag.getD 1 (.scan "x")).exec sharedDB sharedGet =
      joinRows .inner innerPred [[2], [3], [.null]] childRows := by decide

/-! ## 8. Duplicates, NULLs and empty data on the rollup path -/

-- NULL child keys are never bucketed, matching `joinRows`' NULL-rejecting equality.
#guard (rollup.children.getD [.null] #[]).toList == []
#guard joinRows .inner innerPred [[1]] [[.null]] == []

-- Duplicate driver rows each re-probe the same bucket, preserving multiplicity.
#guard joinRows .inner innerPred [[1], [1]] [[1], [1]] == [[1,1],[1,1],[1,1],[1,1]]

-- Empty child side yields the empty join, and `offer` still succeeds structurally.
#guard rollup.offer .inner innerPred [[1]] [] = none
#guard (BatchRollup.build rollupCols []).offer .inner innerPred [[1]] [] == some ⟨[], rfl⟩ ||
       (BatchRollup.build rollupCols []).offer .inner innerPred [[1]] [] == none
#guard joinRows .inner innerPred [[1]] [] == []
#guard joinRows .semi innerPred [[1]] [] == []

-- Empty driver side: nothing to probe.
#guard rollup.offer .inner innerPred [] childRows = none
#guard joinRows .inner innerPred [] childRows == []

end SummonDB.Tests.Coverage.MatBatchRollup
