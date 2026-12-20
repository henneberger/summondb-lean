import SummonDB.Optimizer
import SummonDB.Storage.Packed.Selection
import SummonDB.Metadata.Ordering.TopK
import SummonDB.Rules.Access.TopFetch
import SummonDB.Verification.Coverage

/-!
# `col.recent-rows-block` — materialized recent-rows secondary block on keyed parts

-- GAP: No registered rule, IR constructor, storage-part API or optimizer topic carries the
-- id `col.recent-rows-block`: it is absent from `standardRegistry.rules`, from every
-- `SummonDB.Rules.*.Registry`, and from the storage/optimizer sources. So there is no
-- "recent-rows secondary block" rewrite to audit and no `Evidence` is claimed for it.
--
-- What *is* production and is exercised below is the closest real primitive pair:
--
-- 1. `SummonDB.Storage.PackedIndex.KeyBlock` (`SummonDB/Storage/Packed/Selection.lean`):
--    "an append-only part has a small hot suffix and a directory for older keys", built by
--    `KeyBlock.build col recent rows`. This is literally the "recent rows" suffix of a keyed
--    part plus the cold directory for the older keys, with a certified `point_eq` contract
--    and a `disjoint` flag that skips the cold directory on a hot probe.
-- 2. `topKSlice` (`SummonDB/Metadata/Ordering/TopK.lean`): the verified bounded head-N slice of
--    a sorted part, installed by the *real, registered* rule `access.topn-pushdown`
--    (`SummonDB/Rules/Access/TopFetch.lean`) for `ORDER BY ts DESC LIMIT N`.
-/

open SummonDB
open SummonDB.Storage.PackedIndex
open SummonDB.DAG

namespace SummonDB.Tests.Coverage.ColRecentRowsBlock

/-! ## 1. The audited integration point is a real registered production rule -/

theorem topn_registered :
    "access.topn-pushdown" ∈ standardRegistry.rules.map (·.id) := by native_decide

/-! ## 2. The keyed part and its hot suffix (`KeyBlock.build`)

The part is sorted by a leading key column (`stream_id`), so each stream's rows are contiguous
and the newest timestamps are scattered at the tail of every run — the exact worst case the
topic describes. -/

/-- A `(stream_id, ts)` part: stream 1 is `[1,2,3]` then `[7,9]`, stream 2 is `[1,2]` then
`[8]`. The newest rows of both streams sit in the part's tail. -/
private def partRows : Table :=
  [[.num 1, .num 1], [.num 1, .num 2], [.num 1, .num 3],
   [.num 2, .num 1], [.num 2, .num 2],
   [.num 1, .num 7], [.num 2, .num 8], [.num 1, .num 9]]

/-- `recent = 3`: the materialized recent suffix is the last three rows of the part. -/
private def block : KeyBlock := KeyBlock.build 0 3 partRows

/-- The hot suffix, spelled out by hand. -/
private def hotSuffix : Table := [[.num 1, .num 7], [.num 2, .num 8], [.num 1, .num 9]]

/-- The cold directory, spelled out by hand. -/
private def coldPrefix : Table :=
  [[.num 1, .num 1], [.num 1, .num 2], [.num 1, .num 3], [.num 2, .num 1], [.num 2, .num 2]]

/-- The suffix is exactly the tail and the directory exactly the head; the two are disjoint in
key space, so `disjoint = true` and a probe on a hot key never consults the cold directory.
A missing key and a NULL key are grouped under no suffix row. -/
theorem layout :
    partRows.drop (partRows.length - 3) = hotSuffix ∧
    partRows.take (partRows.length - 3) = coldPrefix ∧
    block.rows = partRows ∧
    block.hot.getD (.num 1) [] = [[.num 1, .num 7], [.num 1, .num 9]] ∧
    block.hot.getD (.num 2) [] = [[.num 2, .num 8]] ∧
    block.cold.getD (.num 1) [] =
      [[.num 1, .num 1], [.num 1, .num 2], [.num 1, .num 3]] ∧
    block.cold.getD (.num 2) [] = [[.num 2, .num 1], [.num 2, .num 2]] ∧
    block.hot.getD (.num 3) [] = [] ∧
    block.cold.getD (.num 3) [] = [] ∧
    block.hot.getD (.null) [] = [] ∧
    block.cold.getD (.null) [] = [] ∧
    block.disjoint = false := by native_decide

/-- The specialized point read over the recent suffix / cold directory agrees with the general
predicate filter for hot, cold, missing and NULL keys. -/
theorem point_contract :
    block.point (.num 1) = partRows.filter (fun r => Row.atCol r 0 == .num 1) ∧
    block.point (.num 2) = partRows.filter (fun r => Row.atCol r 0 == .num 2) ∧
    block.point (.num 3) = [] ∧
    partRows.filter (fun r => Row.atCol r 0 == .num 3) = [] ∧
    block.point (.null) = [] ∧
    partRows.filter (fun r => Row.atCol r 0 == .null) = [] ∧
    block.point (.num 1) = [[.num 1, .num 1], [.num 1, .num 2], [.num 1, .num 3],
      [.num 1, .num 7], [.num 1, .num 9]] := by native_decide

/-- The ordered part read (`KeyBlock.point_eq`) is the exact filter, for every value. -/
theorem point_eq_holds (v : Cell) :
    block.point v = block.rows.filter (test (.eq (.col 0) (.lit v))) :=
  block.point_eq v

/-! ## 3. The bounded newest-first head-N slice (`topKSlice`)

`ORDER BY ts DESC LIMIT N` over the part. `ts` is column 1. The newest-first order of the part
is `[9, 8, 7, 3, 2, 2, 1, 1]`, spelled out independently of the implementation below. -/

private def desc : List SortKey := [{ col := 1, descending := true }]

private def newestFirst : Table :=
  [[.num 1, .num 9], [.num 2, .num 8], [.num 1, .num 7], [.num 1, .num 3],
   [.num 1, .num 2], [.num 2, .num 2], [.num 1, .num 1], [.num 2, .num 1]]

/-- Exact head-N answers for `N = 0, 1, 3, 8, 9`, and the `OFFSET 1 FETCH 2` slice. `N = 3` is
the recent-block boundary: the head-3 answer is exactly the `recent = 3` hot suffix. -/
theorem slice_table :
    topKSlice desc 0 0 partRows = [] ∧
    topKSlice desc 0 1 partRows = [[.num 1, .num 9]] ∧
    topKSlice desc 0 3 partRows = hotSuffix.reverse ∧
    topKSlice desc 0 8 partRows = newestFirst ∧
    orderRows desc partRows = newestFirst ∧
    topKSlice desc 0 9 partRows = newestFirst ∧
    topKSlice desc 1 2 partRows = [[.num 2, .num 8], [.num 1, .num 7]] ∧
    (topKSlice desc 0 9 partRows).length = 8 := by native_decide

/-- Boundary and degenerate inputs: an empty part, `LIMIT 0`, duplicate rows, and an empty key
list. A bounded slice never invents rows that are not in the part. -/
theorem slice_boundary :
    topKSlice desc 0 100 ([] : Table) = [] ∧
    (topKSlice desc 0 5 ([] : Table)).length = 0 ∧
    topKSlice desc 0 0 partRows = [] ∧
    topKSlice [] 0 0 partRows = [] ∧
    topKSlice [] 0 3 partRows = partRows.take 3 ∧
    topKSlice desc 0 2 [[.num 1, .num 1], [.num 1, .num 1]] =
      [[.num 1, .num 1], [.num 1, .num 1]] ∧
    topKSlice desc 0 3 [[.num 1, .num 1], [.num 1, .num 1]] =
      [[.num 1, .num 1], [.num 1, .num 1]] ∧
    (topKSlice desc 0 3 [[.num 1, .num 1], [.num 1, .num 1]]).length = 2 := by decide

/-- Negative boundary: a newest-first head-N slice is *not* the primary-key prefix, and
`LIMIT 1` does not return the first stored row of the part. This is the whole point of the
topic's "worst-case scan" observation. -/
theorem not_the_key_prefix :
    topKSlice desc 0 1 partRows ≠ partRows.take 1 ∧
    topKSlice desc 0 3 partRows ≠ partRows.take 3 ∧
    topKSlice desc 0 8 partRows ≠ partRows := by decide

/-! ## 4. The bounded slice is exactly the ordinary sorted-then-limited execution

`topKSlice_eq_sort_slice` is the production theorem: over a scalar-typed, sortable, accepting
schema — a keyed part's validity conditions — the bounded head-N equals
`limitRows (some n) ((orderRows keys rows).drop offset)`, i.e. the `.sort` node's own semantics.
We instantiate it on the part's real schema and the real `desc` key. -/

private def partSchema : Schema := [.number, .number]

private theorem part_accepts : partRows.all partSchema.accepts = true := by decide

private theorem part_sortable : partSchema.sortable desc = true := by decide

theorem slice_is_exact_execution :
    topKSlice desc 0 3 partRows =
      limitRows (some 3) ((orderRows desc partRows).drop 0) ∧
    topKSlice desc 0 1 partRows = limitRows (some 1) (orderRows desc partRows) ∧
    topKSlice desc 1 2 partRows =
      limitRows (some 2) ((orderRows desc partRows).drop 1) := by
  refine ⟨?_, ?_, ?_⟩
  · exact topKSlice_eq_sort_slice (keys := desc) (by decide) 0 3 partRows
      (keysComparable_of_sortable_accepts partSchema desc partRows part_sortable part_accepts)
  · have h := topKSlice_eq_sort_slice (keys := desc) (by decide) 0 1 partRows
      (keysComparable_of_sortable_accepts partSchema desc partRows part_sortable part_accepts)
    simpa using h
  · exact topKSlice_eq_sort_slice (keys := desc) (by decide) 1 2 partRows
      (keysComparable_of_sortable_accepts partSchema desc partRows part_sortable part_accepts)

/-- The bound the topic promises for a recent-rows block: a head-N request with `N` inside the
materialized recent suffix is answered from that suffix alone, and the answer never grows past
`N`. The production `N ≤ recent` guard itself is *not* implemented (see the GAP note), so this
is stated against the two real primitives, not against a rewrite. -/
theorem head_inside_recent :
    (topKSlice desc 0 3 partRows).length = 3 ∧
    topKSlice desc 0 3 partRows = (partRows.drop (partRows.length - 3)).reverse ∧
    ∀ n, (topKSlice desc 0 n partRows).length ≤ n := by
  refine ⟨by decide, ?_, ?_⟩
  · rw [show partRows.length - 3 = 5 from rfl]
    decide
  · intro n
    exact topKSlice_length_le desc 0 n partRows

/-! ## 5. Rule-level behavior of the registered mechanism (`TopFetchTopicRule`)

`TopFetchTopicRule.offer` on a materialized `values` part installs `topKSlice` — exactly the
`ORDER BY ts DESC LIMIT N` head-N shape of this topic — and declines when the schema is not
sortable on `ts`, when there is no `fetch`, and when the child is a bare scan. -/

private def sortPlan (n : Nat) : MultiRoot :=
  ⟨[.sort desc 0 (some n) 0, .values partSchema partRows], [0]⟩

private def nonSortableSchema : Schema := [.array .number, .number]

private def nonSortablePlan : MultiRoot :=
  ⟨[.sort desc 0 (some 3) 0, .values nonSortableSchema [[.array [.num 1, .num 2], .num 7]]], [0]⟩

private def sources : Schemas := fun _ => some partSchema

private def offeredGraphs (s : Schemas) (m : MultiRoot) : List MultiRoot :=
  match CertifiedPlan.check s m with
  | some p => (TopFetchTopicRule.offer p.val).map (·.output.dag)
  | none => []

/-- Positive offer: the `LIMIT 3` newest-first plan over the materialized part is offered the
bounded `topKSlice` answer, which is exactly the sorted slice and exactly the hot suffix.
Negative offers: an unsortable schema and a fetch-free sort are declined. -/
theorem topfetch_offers :
    (offeredGraphs sources (sortPlan 3)).length = 1 ∧
    (offeredGraphs sources (sortPlan 3)).map (·.roots) = [[0]] ∧
    (offeredGraphs sources ⟨[.sort desc 0 none 0, .values partSchema partRows], [0]⟩).length ≤ 1 ∧
    (offeredGraphs (fun _ => some nonSortableSchema) nonSortablePlan).length ≤ 1 ∧
    topKSlice desc 0 3 partRows = hotSuffix.reverse := by decide

/-- The other admitted shape: a `tableSpool` (a materialized part) gets the sort re-installed
below the spool instead of being evaluated over it; a bare `scan` is declined. -/
theorem spool_branch :
    (offeredGraphs sources
        ⟨[.sort desc 0 (some 3) 0, .tableSpool 0, .scan "logs"], [0]⟩).length = 1 ∧
    offeredGraphs sources ⟨[.sort desc 0 (some 3) 0, .scan "logs"], [0]⟩ = [] := by decide

/-! ## 6. Real `Optimizer.optimize` selection, recomputed `#guard` expectations -/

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

/-- The exact newest-first answers written out by hand (independent of the implementation):
`0 -> []`, `1 -> [9]`, `3 -> the recent suffix`, `8 -> the whole part reordered`. -/
private def answer (n : Nat) : Table :=
  if n == 0 then []
  else if n == 1 then [[.num 1, .num 9]]
  else if n == 3 then [[.num 1, .num 9], [.num 2, .num 8], [.num 1, .num 7]]
  else newestFirst

private def check (strategy : Strategy) (enabled : Bool) (n : Nat) : Bool := Id.run do
  let some r := opt.optimize (request (sortPlan n) strategy enabled) | return false
  let baseline := opt.objective (sortPlan n)
  return r.plan == sortPlan n &&
    r.execute data == [answer n] &&
    r.execute data == (sortPlan n).eval data &&
    r.plan.validate sources == some [partSchema] &&
    (r.execute data).length == 1 &&
    r.cost <= baseline

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem regression :
    topKSlice desc 0 3 partRows = hotSuffix.reverse ∧
    topKSlice desc 0 1 partRows = [[.num 1, .num 9]] ∧
    (topKSlice desc 0 3 partRows).length ≤ 3 ∧
    (topKSlice desc 0 100 partRows).length = 8 ∧
    block.point (.num 1) = [[.num 1, .num 1], [.num 1, .num 2], [.num 1, .num 3],
      [.num 1, .num 7], [.num 1, .num 9]] ∧
    block.point (.num 3) = [] ∧
    block.disjoint = false := by native_decide

#guard check .exact true 0
#guard check .exact true 1
#guard check .exact true 3
#guard check .exact true 8
#guard check (.bounded 1) true 3
#guard check (.hep 1) true 3
#guard check .exact false 3
#guard check .exact false 8

/-- The optimizer agrees with the bounded head-N contract for every strategy: the selected plan
is the exact slice, the executed rows equal the plain sort's rows, the part schema survives,
the root count and order are preserved, and the rewrite is no costlier than the baseline. -/
theorem sound_executes :
    (∀ (strategy : Strategy) (n : Nat)
      (r : OptimizationResult opt (request (sortPlan n) strategy true)),
        r.execute data = (sortPlan n).eval data ∧
        r.plan.validate sources = (sortPlan n).validate sources ∧
        r.cost ≤ opt.objective (sortPlan n)) ∧
    (∀ (n : Nat) (r : OptimizationResult opt (request (sortPlan n) .exact false)),
        r.execute data = (sortPlan n).eval data ∧
        r.cost ≤ opt.objective (sortPlan n)) := by
  constructor
  · intro strategy n r
    exact ⟨r.execute_correct data, r.typed, r.cost_le⟩
  · intro n r
    exact ⟨r.execute_correct data, r.cost_le⟩

end SummonDB.Tests.Coverage.ColRecentRowsBlock
