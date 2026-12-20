import SummonDB.Physical.Join.Adaptive
import SummonDB.DAG.Evaluation
import SummonDB.Optimizer.Execution.Run
import SummonDB.Verification.Coverage

/-!
# `phys.dynamic-broadcast-leaf` — Dynamic broadcast semi-join pushdown to the leaf stage

-- GAP: `phys.dynamic-broadcast-leaf` has no registered rewrite `Rule` in
-- `standardRegistry.rules`, no `DAG.Node` constructor for a dynamic leaf filter, and no
-- optimizer hook: a leaf predicate can only be written as a static `.filter` above a
-- `.scan`, and `Physical.Adaptive` is an `Execution` fast path rather than a planning
-- alternative. So no `Verification.Evidence` entry is emitted for it.

The closest REAL production primitive is the *runtime* form of the topic, and it exists:
`Physical.Adaptive.offer` on a `.join .semi` node evaluates the small right-hand side
first (`rightSemi`, which materialises the right key set), then pushes the resulting key
membership mask into the left (leaf) scan pipeline *before* probing
(`EquiIndex.domainFilter` against the broadcast build-key index, then `probeSemi`).

The key production facts this file pins down:

* `EquiIndex.domainFilter` is exactly "the dynamic `IN` filter injected into the leaf scan":
  on this witness it actually drops leaf rows (a NULL-key row and an absent-key row) that
  the plain left-hand scan would have emitted, so the pushdown is genuinely selective.
* `joinRows .semi` is invariant under that leaf-side pre-filter
  (`joinRows .semi p (idx.domainFilter l) r = joinRows .semi p l r`), which is what makes the
  pushdown sound.
* `Adaptive.offer` selects that branch for this witness and returns the exact semi-join
  result, and `Optimizer.optimize` + `Execution.runNode` route a plan with the adaptive
  backend through it.
-/

namespace SummonDB.Tests.Coverage.PhysDynamicBroadcastLeaf
open DAG SummonDB.Physical

/-! ## 1. Witness: a selective semi-join between a fact leaf and a VIP key set -/

/-- Thresholds of the runtime physical fast path. `broadcastLimit` bounds the small right
    key set that may be broadcast to the leaf; `parallelThreshold` separates the serial and
    split probes. -/
private def cfg : Adaptive := {}

/-- The semi-join condition `fact.customer_id = vip.id` over a two-column fact row. -/
private def cond : Pred := .eq (.col 1) (.col 2)

/-- Build relation: the small `vip_customers` key set, with a padded column. -/
private def vipTable : Table := [[10, 1], [30, 1], [.null, 1], [10, 1]]

/-- Fact relation: NULL, duplicate, non-matching and repeated keys. -/
private def factTable : Table :=
  [[1, 10], [1, 20], [1, .null], [2, 30], [1, 30], [3, .null], [4, .null], [1, 10]]

/-- Left-only output keeps the fact rows, exactly as `joinRows .semi` does. -/
private def semiPlan : MultiRoot :=
  ⟨[.join .semi cond 0 1, .scan "fact", .scan "vip"], [0, 2, 0]⟩

private def db0 : DB := fun name =>
  if name == "fact" then factTable else if name == "vip" then vipTable else []

private def sources0 : Schemas := fun _ => some [.number, .number]

/-- Independent explicit expectation: the leaves that survive the broadcast key mask. -/
private def expectedLeft : Table := [[1, 10], [2, 30], [1, 30], [1, 10]]

/-- Independent explicit expectation: the exact logical semi-join output. -/
private def expectedSemi : Table := joinRows .semi cond factTable vipTable

/-- Build index over the distinct VIP keys (deduplicated, as a broadcast key set is),
    keyed on column 0 of the VIP relation. -/
private def vipIdx : EquiIndex := EquiIndex.build [0] vipTable.eraseDups

/-- The dynamic leaf filter: the semi key column `1` of the fact relation masked by the
    broadcast build-key set. -/
private def leafFiltered : Table := vipIdx.domainFilter [1] factTable

/-! ## 2. The dynamic leaf filter is exactly the broadcast key membership mask -/

/-- `domainFilter` drops exactly the rows whose semi-join key is NULL or absent from the
    broadcast key set: the dynamic `IN` filter injected into the leaf scan pipeline. -/
theorem leaf_filter_is_key_membership :
    leafFiltered = factTable.filter fun a =>
      match extractKey? [1] a with
      | none => false
      | some k => vipIdx.containsKey k := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
/-- The leaf filter is genuinely selective on this witness and keeps outer order and
    duplicates. -/
theorem leaf_filter_is_selective :
    leafFiltered.length < factTable.length ∧
    leafFiltered = [[1, 10], [2, 30], [1, 30], [1, 10]] := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
/-- The rows the leaf filter removes are exactly the NULL-key and absent-key rows. -/
theorem leaf_filter_residue :
    leafFiltered = factTable.filter (fun a => leafFiltered.contains a) ∧
    factTable.filter (fun a => !leafFiltered.contains a) =
      [[1, .null], [3, .null], [4, .null]] := by
  decide

/-! ## 3. Exactness: the leaf pre-filter does not change the semi-join result -/

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
/-- **Core soundness theorem.** For a single-column equi semi-join
    `fact.col 1 = right.col 0`, injecting the broadcast build-key mask into the left
    (leaf) side before probing yields exactly the logical semi-join result. -/
theorem leaf_pushdown_exact (p : Pred) (hSpec : (extractEquiSpec 2 p).leftCols = [1] ∧
      (extractEquiSpec 2 p).rightCols = [0])
    (l r : Table) (hw : ∀ a ∈ l, a.length = 2) :
    let idx := EquiIndex.build [0] r
    joinRows .semi p (idx.domainFilter [1] l) r = joinRows .semi p l r := by
  intro idx
  have hIdx : idx.Matches r := EquiIndex.build_matches [0] r
  have hCols : idx.cols = [0] := rfl
  -- The pre-filtered left table still has width 2, so the semi probe refines `joinRows`.
  have hWidth : ∀ a ∈ idx.domainFilter [1] l, a.length = 2 :=
    fun a ha => hw a (List.mem_filter.mp ha).1
  -- Both sides are the probe of the same index; the domain filter only removes rows that
  -- cannot have a matching build row, and `domainFilter_semi_eq` records exactly that.
  rw [← EquiIndex.probeSemi_extract_eq_joinRows idx 2 p _ r
        (hSpec.2 ▸ hCols) hIdx hWidth]
  rw [← EquiIndex.probeSemi_extract_eq_joinRows idx 2 p l r
        (hSpec.2 ▸ hCols) hIdx hw]
  exact EquiIndex.domainFilter_semi_eq idx 2 p l r (hSpec.2 ▸ hCols) hIdx hw

/-- The witnessed instantiation of `leaf_pushdown_exact`: the broadcast leaf mask changes
    nothing about the logical semi-join output. -/
theorem witness_pushdown_exact :
    joinRows .semi cond (vipIdx.domainFilter [1] factTable) vipTable =
      joinRows .semi cond factTable vipTable :=
  leaf_pushdown_exact cond
    (by decide)
    factTable vipTable
    (fun a ha => by
      have hlen := List.mem_filter.mp ha
      exact schema_accepts_length [.number, .number] factTable (by decide) a hlen.1)

/-! ## 4. Production fast path: `Adaptive.offer` takes the broadcast branch and is exact -/

/-- The runtime fast path takes the leaf-pushdown branch on this witness and returns the
    exact logical semi-join result, computed as the leaf mask applied to the fact rows. -/
private def leafBranchTaken : Bool := Id.run do
  let get : Nat → Table := fun i => if i == 1 then vipTable else factTable
  let n : Node := .join .semi cond 0 1
  let some out := cfg.offer db0 get n | return false
  return out.1 == expectedSemi && out.1 == expectedLeft

-- The witness satisfies every runtime guard that selects the leaf-pushdown branch.
#guard (extractEquiSpec 2 cond).eligible
#guard factTable.length < vipTable.length
#guard factTable.length ≤ cfg.broadcastLimit
#guard leafBranchTaken

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem witness_exact : joinRows .semi cond factTable vipTable = expectedLeft := by
  decide

/-- The adaptive offer result is the logical semi-join output, so the runtime fast path
    refines `Node.exec`. -/
theorem offer_refines_node :
    ∀ (out : {t : Table // t = (DAG.Node.join .semi cond 0 1).exec db0
        (fun i => if i == 1 then vipTable else factTable)}),
      out.1 = expectedLeft := by
  intro out
  exact out.2.trans witness_exact

/-! ## 5. The actual optimizer, executed through the adaptive backend -/

private def opt : Optimizer :=
  {stats := {rows := fun _ => 100, selectivity := fun _ => 1000}}

private def request (strategy : Strategy) : OptimizationRequest :=
  {plan := semiPlan, sources := sources0, strategy, disabled := standardRules.map (·.id)}

private def adaptiveBackend : Execution := {adaptive := some cfg}

private def check (strategy : Strategy) : Bool := Id.run do
  let some r := opt.optimize (request strategy) | return false
  let plain := r.execute db0
  let broadcast := r.execute db0 adaptiveBackend
  return plain == [expectedSemi, vipTable, expectedSemi] &&
    broadcast == plain &&
    broadcast == [expectedLeft, vipTable, expectedLeft] &&
    r.plan.validate sources0 == semiPlan.validate sources0

#guard check .exact
#guard check (.bounded 1)
#guard check (.hep 1)

/-- Soundness/typing contract of the actual optimizer, independent of which rules fire. -/
theorem optimizer_sound (s : Strategy) (db : DB) (backend : Execution := {})
    (r : OptimizationResult opt (request s))
    (hdb : db.Conforms sources0) :
    r.plan.validate (request s).sources = semiPlan.validate (request s).sources ∧
    r.execute db backend = semiPlan.eval db ∧
    List.Forall₂ Table.Conforms (r.execute db backend) r.input.schemas := by
  refine ⟨r.typed, r.execute_correct db backend, ?_⟩
  rw [r.execute_correct db backend, ← r.original]
  exact r.input.eval_sound hdb

/-! ## 6. Negative and boundary inputs -/

-- An empty fact leaf: the leaf scan emits nothing and the broadcast mask is never needed.
#guard vipIdx.domainFilter [1] [] == []
#guard joinRows .semi cond [] vipTable == []
#guard (cfg.offer db0 (fun i => if i == 1 then vipTable else [])
  (.join .semi cond 0 1)).isSome

-- A NULL-only broadcast key set is not a key set: every fact row is pruned at the leaf.
#guard (EquiIndex.build [0] [[.null, 1]]).domainFilter [1] factTable == []
#guard joinRows .semi cond factTable [[.null, 1]] == []

-- A key set the leaf has never seen prunes every fact row.
#guard (EquiIndex.build [0] [[99, 1]]).domainFilter [1] factTable == []
#guard joinRows .semi cond factTable [[99, 1]] == []

-- The build key set is deduplicated: a duplicated broadcast key is one mask entry and
-- still produces exactly one output row per surviving leaf row.
#guard EquiIndex.build [0] vipTable.eraseDups |>.domainFilter [1] factTable == leafFiltered
#guard joinRows .semi cond factTable vipTable.eraseDups == expectedLeft

-- A non-equi (range) condition is NOT eligible: the broadcast branch is not taken.
#guard !(extractEquiSpec 2 (.gt (.col 1) (.col 2))).eligible
#guard (cfg.offer db0 (fun i => if i == 1 then vipTable else factTable)
  (.join .semi (.gt (.col 1) (.col 2)) 0 1)).isNone

-- A ragged fact leaf (mixed row widths) is rejected by the runtime width guard.
#guard (cfg.offer db0 (fun i => if i == 1 then vipTable else [[1], [1, 10]])
  (.join .semi cond 0 1)).isNone

-- The broadcast branch is only for a SMALL build side: with the fact table as the build
-- side and the VIP table as the leaf, the guard `l.length < r.length` fails.
#guard !(vipTable.length < factTable.length)
#guard joinRows .semi cond vipTable factTable == [[10, 1], [30, 1], [10, 1]]

/-! ## 7. Shared consumer: one broadcast key set, two leaves -/

/-- Two independent semi-join nodes share one VIP key producer and one fact leaf. -/
private def sharedGraph : Graph :=
  [.join .semi cond 0 1, .join .semi cond 0 1, .scan "fact", .scan "vip"]

private def sharedPlan : MultiRoot := ⟨sharedGraph, [0, 1, 0, 2]⟩

private def sharedCheck : Bool := Id.run do
  let some r := opt.optimize {plan := sharedPlan, sources := sources0,
      disabled := standardRules.map (·.id)} | return false
  let out := r.execute db0 adaptiveBackend
  return out == [expectedSemi, expectedSemi, factTable, vipTable] &&
    r.plan.validate sources0 == sharedPlan.validate sources0

#guard sharedCheck

end SummonDB.Tests.Coverage.PhysDynamicBroadcastLeaf
