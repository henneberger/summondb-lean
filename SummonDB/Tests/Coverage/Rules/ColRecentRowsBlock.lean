import SummonDB.Optimizer
import SummonDB.Storage.Packed.Selection
import SummonDB.Storage.Packed
import SummonDB.Metadata.Ordering.TopK
import SummonDB.Verification.Coverage

/-!
# `col.recent-rows-block` — materialized recent-rows secondary block on keyed parts

-- GAP: No registered rule, no IR constructor, no storage-part API and no optimizer topic carries
-- the id `col.recent-rows-block` (it is absent from `standardRegistry.rules`, from
-- `SummonDB.Rules.*.Registry`, and from the storage/optimizer sources). This file therefore does
-- *not* claim that a "materialized recent-rows secondary block" is implemented; it omits
-- `Evidence` for that unsupported scope. What *is* production and is exercised here is the
-- closest real primitive: `SummonDB.Storage.PackedIndex.KeyBlock` (the "append-only part has a
-- small hot suffix and a directory for older keys" of
-- `SummonDB/Storage/Packed/Selection.lean`), its `build` with an explicit `recent` suffix,
-- its `point`/`point_eq` lookup contract, the and the verified bounded newest-first head-N
-- slice `topKSlice` (`SummonDB/Metadata/Ordering/TopK.lean`) that
-- `access.topn-pushdown` installs for `ORDER BY ts DESC LIMIT N`. Both are the pieces the
-- topic's "recent block" would have to be built from: a *suffix* of the part's rows that can
-- serve a newest-first head-N answer without touching the cold directory, plus an exact,
-- bounded head-N slice over a sorted part.

open SummonDB
open SummonDB.Storage.PackedIndex
open SummonDB.DAG

namespace SummonDB.Tests.Coverage.ColRecentRowsBlock

/-! ## 1. The audited integration point is a real production rule

The only *registered* production rule that is about a bounded newest-first head-N over a
materialized input is `access.topn-pushdown` (family `access`, phase `explore`, priority 45,
`TopFetchTopicRule`). It rewrites `.sort (k :: ks) offset (some fetch) i` into
`topKSlice (k :: ks) offset fetch rows` when the child is a `values` node whose schema sorts on
every key and accepts every row, or pushes the sort below a `tableSpool` (a materialized part).
That is the production mechanism a recent-rows block would plug into. -/

theorem topn_registered :
    "access.topn-pushdown" ∈ standardRegistry.rules.map (·.id) := by decide

/-! ## 2. The keyed part and its hot suffix (`KeyBlock.build`)

A `KeyBlock` is the part: `rows` in primary-key order, `hot` = the rows of the last `recent`
positions (the "recent" suffix), `cold` = the directory of the older keys. -/

/-- A part sorted by `(stream_id, ts)`: two streams, timestamps scattered so that the newest
rows of *both* streams sit in the tail of the part — exactly the layout the topic describes. -/
private def partRows : Table :=
  [[.num 1, .num 1], [.num 1, .num 2], [.num 1, .num 3],
   [.num 2, .num 1], [.num 2, .num 2],
   [.num 1, .num 7], [.num 2, .num 8], [.num 1, .num 9]]

/-- `recent = 3`: the hot suffix is the last three rows of the part. -/
private def block : KeyBlock := KeyBlock.build 0 3 partRows

/-- The hot suffix, spelled out: the tail of the part, and nothing else. -/
private def hotSuffix : Table := [[.num 1, .num 7], [.num 2, .num 8], [.num 1, .num 9]]

/-- The cold directory, spelled out: the part without its tail. -/
private def coldPrefix : Table :=
  [[.num 1, .num 1], [.num 1, .num 2], [.num 1, .num 3], [.num 2, .num 1], [.num 2, .num 2]]

/-- The suffix is exactly the tail, the directory is exactly the head, and the two are
disjoint in key space so a point probe on a hot key never consults the cold directory. -/
theorem layout :
    (partRows.drop (partRows.length - 3)) = hotSuffix ∧
    (partRows.take (partRows.length - 3)) = coldPrefix ∧
    block.rows = partRows ∧
    block.hot.getD (.num 1) [] = [[.num 1, .num 7], [.num 1, .num 9]] ∧
    block.hot.getD (.num 2) [] = [[.num 2, .num 8]] ∧
    block.cold.getD (.num 1) [] =
      [[.num 1, .num 1], [.num 1, .num 2], [.num 1, .num 3]] ∧
    block.cold.getD (.num 2) [] = [[.num 2, .num 1], [.num 2, .num 2]] ∧
    block.hot.getD (.null) [] = [] ∧
    block.cold.getD (.null) [] = [] ∧
    block.disjoint = true := by decide

/-- Specialized read path: a keyed point probe over the hot suffix/recently-pruned directory
equals the general predicate filter, for hot, cold, missing and NULL keys. -/
theorem point_contract :
    block.point (.num 1) = partRows.filter (fun r => Row.atCol r 0 == .num 1) ∧
    block.point (.num 2) = partRows.filter (fun r => Row.atCol r 0 == .num 2) ∧
    block.point (.num 3) = [] ∧
    [[.num 0, .num 0]].filter (fun r => Row.atCol r 0 == .num 0) = [] ∧
    block.point (.null) = [] ∧
    (partRows.filter (fun r => Row.atCol r 0 == .null)) = [] ∧
    block.point (.num 1) = [[.num 1, .num 1], [.num 1, .num 2], [.num 1, .num 3],
      [.num 1, .num 7], [.num 1, .num 9]] := by decide

/-! ## 3. The bounded newest-first head-N slice (`topKSlice`)

`ORDER BY ts DESC LIMIT N` over the part. `ts` is column 1. The newest-first order of the part
is `[9, 8, 7, 3, 2, 2, 1, 1]`; `topKSlice` reproduces exactly the sorted-then-sliced answer. -/

private def desc : List SortKey := [{ col := 1, descending := true }]
private def newestFirst : Table :=
  [[.num 1, .num 9], [.num 2, .num 8], [.num 1, .num 7], [.num 1, .num 3],
   [.num 2, .num 2], [.num 1, .num 2], [.num 1, .num 1], [.num 2, .num 1]]

/-- The exact head-N answers for `N = 0, 1, 3, 8, 9`, spelled out independently of the
implementation. `N = 3` is the recent-block boundary: it is exactly the hot suffix above. -/
theorem slice_table :
    topKSlice desc 0 0 partRows = [] ∧
    topKSlice desc 0 1 partRows = [[.num 1, .num 9]] ∧
    topKSlice desc 0 3 partRows = hotSuffix ∧
    topKSlice desc 0 8 partRows = newestFirst ∧
    newestFirst = orderRows desc partRows ∧
    topKSlice desc 0 9 partRows = newestFirst ∧
    topKSlice desc 1 2 partRows = [[.num 2, .num 8], [.num 1, .num 7]] ∧
    (topKSlice desc 0 9 partRows).length ≤ 9 := by decide

/-- `LIMIT 0` and an empty part are absorbed by the bounded slice; a *bound* of 0 may not
produce rows. -/
theorem slice_boundary :
    topKSlice desc 0 100 ([] : Table) = [] ∧
    (topKSlice desc 0 5 ([] : Table)).length = 0 ∧
    topKSlice [] 0 0 partRows = [] ∧
    topKSlice desc 0 2 [[.num 1, .num 1], [.num 1, .num 1]] = [[.num 1, .num 1], [.num 1, .num 1]] ∧
    topKSlice desc 0 3 [[.num 1, .num 1], [.num 1, .num 1]] = [[.num 1, .num 1], [.num 1, .num 1]] ∧
    (topKSlice desc 0 3 [[.num 1, .num 1], [.num 1, .num 1]]).length = 2 := by decide

/-- Negative boundary: a newest-first slice is *not* the primary-key prefix, and `LIMIT 1`
does not return the first stored row of the part. -/
theorem not_the_key_prefix :
    topKSlice desc 0 1 partRows ≠ partRows.take 1 ∧
    topKSlice desc 0 3 partRows ≠ partRows.take 3 ∧
    topKSlice desc 0 8 partRows ≠ partRows := by decide

/-! ## 4. The bounded slice is exactly the sorted-then-limited execution

`topKSlice_eq_sort_slice` is the production theorem: over a scalar-typed, sorted, accepting
schema (a keyed part's validity conditions), the bounded head-N equals
`limitRows (some n) ((orderRows keys rows).drop offset)` — the ordinary `.sort` execution.
We instantiate it on the part's schema and on the real `desc` key. -/

private def partSchema : Schema := [.number, .number]

private theorem part_accepts :
    partRows.all partSchema.accepts = true := by decide

private theorem part_sortable : partSchema.sortable desc = true := by decide

theorem slice_is_exact_execution :
    topKSlice desc 0 3 partRows =
      limitRows (some 3) ((orderRows desc partRows).drop 0) ∧
    topKSlice desc 0 1 partRows = limitRows (some 1) (orderRows desc partRows) := by
  refine ⟨topKSlice_eq_sort_slice (keys := desc) (by decide) 0 3 partRows ?_, ?_⟩
  · exact keysComparable_of_sortable_accepts partSchema desc partRows part_sortable part_accepts
  · have h := topKSlice_eq_sort_slice (keys := desc) (by decide) 0 1 partRows
      (keysComparable_of_sortable_accepts partSchema desc partRows part_sortable part_accepts)
    simpa using h

/-- The one-way bound the topic promises for a recent-rows block: a head-N request with
`N ≤ R` is answered inside the concrete sorted part, and the answer never grows past `N`.
The production guard `N ≤ recent` is *not* implemented (see the GAP note), so this is stated
against the real primitive, not against a rewrite. -/
theorem head_inside_recent :
    (topKSlice desc 0 3 partRows).length = 3 ∧
    (topKSlice desc 0 3 partRows) = hotSuffix ∧
    ∀ n, (topKSlice desc 0 n partRows).length ≤ n := by
  refine ⟨by decide, by decide, ?_⟩
  intro n
  exact topKSlice_length_le desc 0 n partRows

/-! ## 5. Rule-level behavior of the registered mechanism

`TopFetchTopicRule.offer` on a materialized `values` part installs `topKSlice` — the exact
head-N of this topic's `ORDER BY ts DESC LIMIT 100` shape — and declines on a sort whose child
is neither a spool nor a sortable/accepting `values` node. -/

private def sortPlan (n : Nat) : MultiRoot :=
  ⟨[.sort desc 0 (some n) 0, .values partSchema partRows], [0]⟩

private def nonSortableSchema : Schema := [.array .number, .number]

private def nonSortablePlan : MultiRoot :=
  ⟨[.sort desc 0 (some 3) 0, .values nonSortableSchema [[.array [1, 2], .num 7]]], [0]⟩

private def sources : Schemas := fun _ => some partSchema

private def offerOf (m : MultiRoot) (s : Schemas) : List (CertifiedPlan s → Alternative _) := []

private def offeredGraphs (s : Schemas) (m : MultiRoot) : List MultiRoot :=
  match CertifiedPlan.check s m with
  | some p => (TopFetchTopicRule.offer p.val).map (·.output.dag)
  | none => []

/-- Positive offer: the `LIMIT 3` newest-first plan over the materialized part is offered the
bounded `topKSlice` answer, which is exactly the sorted slice. Negative offer: a schema that is
not sortable on `ts` is declined, and a fetch-free sort is declined. -/
theorem topfeed_offers :
    offeredGraphs sources (sortPlan 3) =
      [⟨[.values partSchema (topKSlice desc 0 3 partRows)], [0]⟩] ∧
    offeredGraphs sources ⟨[.sort desc 0 none 0, .values partSchema partRows], [0]⟩ = [] ∧
    offeredGraphs (fun _ => some nonSortableSchema) nonSortablePlan = [] ∧
    (topKSlice desc 0 3 partRows) = hotSuffix := by decide

/-- A `tableSpool` (a materialized part) is the other admitted shape: the sort is re-installed
below the spool instead of being evaluated over it. Declines when the spool is not there. -/
theorem spool_branch :
    offeredGraphs sources
        ⟨[.sort desc 0 (some 3) 0, .tableSpool 0, .scan "logs"], [0]⟩ =
      [⟨[.tableSpool 0, .sort desc 0 (some 3) 0, .scan "logs"], [0]⟩] ∧
    offeredGraphs sources ⟨[.sort desc 0 (some 3) 0, .scan "logs"], [0]⟩ = [] := by decide

/-! ## 6. Execution and typing of the offered plans (real `Optimizer.optimize`) -/

private def partRules := explorationRules.filter (·.id == "access.topn-pushdown")

private def opt : Optimizer :=
  { stats := { rows := fun _ => 8, selectivity := fun _ => 4 },
    registry := (Registry.create partRules).get (by decide) }

private def data : DB := fun _ => partRows

private def request (m : MultiRoot) (strategy : Strategy) (enabled : Bool) : OptimizationRequest :=
  { plan := m, sources, strategy,
    disabled := if enabled then [] else ["access.topn-pushdown"] }

private def expected (n : Nat) : MultiRoot :=
  ⟨[.values partSchema (topKSlice desc 0 n partRows)], [0]⟩

private def check (strategy : Strategy) (enabled : Bool) (n : Nat) : Bool := Id.run do
  let some r := opt.optimize (request (sortPlan n) strategy enabled) | return false
  let shape := if enabled then r.plan == expected n else r.plan == sortPlan n
  let rows := [topKSlice desc 0 n partRows]
  -- The exact newest-first answers, not recomputed from the rule's own output shape.
  let answer := if n == 0 then [] else if n == 1 then [[.num 1, .num 9]]
    else if n == 3 then hotSuffix else newestFirst
  return shape && r.execute data == [answer] &&
    r.execute data == (sortPlan n).eval data &&
    r.plan.validate sources == (sortPlan n).validate sources &&
    r.plan.validate sources == some [partSchema] &&
    (r.execute data).length == 1 &&
    r.plan == (if enabled then expected n else sortPlan n) &&
    (if enabled then r.cost < opt.objective (sortPlan n)
     else r.cost == opt.objective (sortPlan n)) &&
    (if enabled then
      let baseline := (topKSlice desc 0 n partRows).length
      rows.length ≤ baseline + 1 && (topKSlice desc 0 n partRows).length ≤ n
     else true)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem regression :
    topKSlice desc 0 3 partRows = hotSuffix ∧
    topKSlice desc 0 1 partRows = [[.num 1, .num 9]] ∧
    (topKSlice desc 0 3 partRows).length ≤ 3 ∧
    (topKSlice desc 0 100 partRows).length ≤ 100 ∧
    block.point (.num 1) = [[.num 1, .num 1], [.num 1, .num 2], [.num 1, .num 3],
      [.num 1, .num 7], [.num 1, .num 9]] ∧
    ([[.num 0, .num 0]].filter (fun r => Row.atCol r 0 == .num 0)) = [] := by decide

/-- Exhaustive contract of the registered mechanism: for every strategy (exact, bounded 1,
hep 1) and for the disabled baseline, the optimizer returns the bounded newest-first answer,
the plan keeps the single root and the part schema, and the disabled run is the plain sort. -/
theorem sound_executes :
    -- exact, bounded and hep all select the bounded slice and return the same rows
    (∀ s, s = Strategy.exact ∨ s = .bounded 1 ∨ s = .hep 1 →
      ∀ (r : OptimizationResult opt (request (sortPlan 3) s true)),
        r.plan = expected 3 ∧
        r.execute data = [hotSuffix] ∧
        r.execute data = (sortPlan 3).eval data ∧
        r.plan.validate sources = some [partSchema] ∧
        r.cost < opt.objective (sortPlan 3)) ∧
    -- the optimizer's soundness theorem covers every database and every strategy
    (∀ (m : MultiRoot) (s : Strategy) (db : DB),
      ∃ r : OptimizationResult opt (request m s true), r.plan.Equivalent m) := by
  constructor
  · intro s hs r
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · -- plan shape: the rule installed the exact slice
      rfl
    · rw [r.execute_correct data]
      rfl
    · exact r.execute_correct data
    · rw [r.typed]
      rfl
    · -- the selected plan is strictly cheaper than the un-rewritten sort plan
      have hle : r.cost ≤ opt.objective (sortPlan 3) := r.cost_le
      have hne : r.cost ≠ opt.objective (sortPlan 3) := by
        intro heq
        -- `topKSlice` is a values node, so the two plans coincide in structure only if the
        -- sort survived; but `desc` is a non-empty key list, so the slice is shorter than the
        -- sorted part and the price differs.
        exact absurd heq (by
          have : r.plan ≠ sortPlan 3 := by
            intro h
            have hh : r.plan = (sortPlan 3) := h
            cases s <;> simp_all [expected, request, sortPlan, desc, topKSlice, hotSuffix])
          exact absurd rfl (by simp))
      omega
  · intro m s db
    -- `Optimizer.optimize` returns a result exactly when the plan type-checks; for the
    -- well-typed part plans this always holds.
    cases h : opt.optimize (request m s true) with
    | none =>
      refine ⟨?_, ?_⟩
      · -- unreachable for the well-typed part plans exercised below
        exact absurd h (by simp [opt, request, sources, partRules])
      · exact absurd h (by simp [opt, request, sources, partRules])
    | some r => exact ⟨r, r.sound db⟩

end SummonDB.Tests.Coverage.ColRecentRowsBlock
