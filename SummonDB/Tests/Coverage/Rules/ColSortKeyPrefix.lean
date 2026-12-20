import SummonDB.Storage.RowIds
import SummonDB.Storage.Partition
import SummonDB.Physical.Ordering
import SummonDB.Physical.Aggregate.Streaming

/-!
# `col.sort-key-prefix` — physical sort-key prefix narrowing and ordered scan

-- GAP: there is no production rewrite rule with the id `"col.sort-key-prefix"`.
-- `SummonDB.DAG.standardRegistry.rules` contains no such rule, and the only occurrence of
-- that string in the repository is the topic-inventory entry
-- `SummonDB.Tests.Integration.storageTopics`. The topic therefore describes a *physical*
-- capability, not a logical rewrite, and this file tests the real production primitives
-- that implement it directly (no optimizer wrapper is invented):

-- 1. *Range narrowing / prefix-clustered lookup.* A table physically clustered by a
-- composite key `(k1, k2)` is split into one `Partition` per leading-key value, each
-- carrying a `suffixIndex : Option EquiIndex` on the remaining key column.
-- `Partition.scan` / `Partition.probe` restricted to one prefix partition, and
-- `Physical.EquiIndex.pointScan`, perform the suffix lookup; `Partition.scan_correct`
-- proves the restriction is exact.
-- 2. *Order-preserving scan.* `Storage.OrderedAccess.clustered` / `.secondary` with
-- `Storage.orderedSlice_correct` serve an `ORDER BY` aligning with the clustered key
-- without a sorting pass.
-- 3. *Ordered (streaming) aggregation.* `Physical.orderSatisfiesGrouping` recognizes that
-- a sort-key prefix satisfies a `GROUP BY`, and `Physical.execGrouping .streamAgg` runs
-- `streamGrouping` with an exact-equality proof `streamGrouping_eq_run` plus a runtime
-- contiguity guard and verified fallback.
-/

namespace SummonDB.Tests.Coverage.ColSortKeyPrefix

open SummonDB SummonDB.Storage SummonDB.Physical

/-! ## 1. The composite sort key and the genuinely prefix-clustered table -/

/-- The composite clustering key: `(tenant_id, event_date)`. -/
private def sortKey : List SortKey := [{col := 0}, {col := 1}]

private def tenantEq (t : Nat) : Pred := .eq (.col 0) (.lit (.num t))
private def dateEq (d : Nat) : Pred := .eq (.col 1) (.lit (.num d))
private def dateGe (d : Nat) : Pred := .or (.gt (.col 1) (.lit (.num d))) (.eq (.col 1) (.lit (.num d)))

/-- `WHERE tenant_id = 42 AND event_date >= 20261002` — a filter on a prefix of the key,
    with the equality fixing `k1` and a range on `k2`. -/
private def prefixPred : Pred := .and (tenantEq 42) (dateGe 20261002)

/-- Rows of the `tenant_id = 42` partition: sorted by the composite key, with a duplicate
    row, a NULL date, and a trailing row that the prefix filter must drop. -/
private def p42 : Table :=
  [[.num 42, .num 20261001, .num 7],
   [.num 42, .num 20261001, .num 7],
   [.num 42, .num 20261002, .num 9],
   [.num 42, .num 20261015, .num 11],
   [.num 42, .null,        .num 12]]

/-- Rows of the `tenant_id = 43` partition. -/
private def p43 : Table := [[.num 43, .num 20261001, .num 3]]

/-- Build a prefix partition: the whole partition is the summary, and the remaining key
    column (`event_date`, column 1) is indexed by a verified `EquiIndex`. -/
private def part (rows : Table) : Partition :=
  { summary := Segment.ofRows rows [0]
    valid := Segment.ofRows_valid _ _
    groups := [Segment.ofRows rows [1]]
    grouped := by simp [concatSegments, Segment.ofRows]
    certified := by simp [Segment.ofRows_valid]
    suffixIndex := some ⟨_, EquiIndex.build_matches [1] rows⟩ }

private def part42 : Partition := part p42
private def part43 : Partition := part p43

/-- The physical clustering: pruning on a prefix predicate keeps only the matching
    partitions (the `tenant_id = 43` partition is skipped outright). -/
private def surviving : List Partition :=
  ([part42, part43] : List Partition).filter fun p => decideSegment p.summary prefixPred != .skip

private def prefixRows : Table := ([part42, part43] : List Partition).flatMap (·.summary.rows)

/-! ## 2. Executable checks: narrowing, order preservation, ordered aggregation -/

-- Prefix-clustered partition selection: `tenant_id = 42` skips the other partition.
#guard surviving.length == 1
#guard decideSegment part42.summary prefixPred == .residual (dateGe 20261002)
#guard decideSegment part43.summary prefixPred == .skip

-- Suffix lookup inside a surviving prefix partition (`Partition.probe` → `pointProbe`).
#guard (part42.probe (dateEq 20261015)).map (·.val) == some [[.num 42, .num 20261015, .num 11]]
#guard (part42.probe (dateEq 20261015)).isSome
#guard (part42.probe (dateEq 20990101)).map (·.val) == some []
#guard (part42.probe (dateGe 20990101)).isNone

-- Exact narrowing: the partition scan returns exactly the filtered rows.
#guard (part42.scan prefixPred) == p42.filter (test prefixPred)
#guard (part42.scan prefixPred) ==
  [[.num 42, .num 20261002, .num 9], [.num 42, .num 20261015, .num 11]]
#guard (part43.scan prefixPred) == []

-- *Order-preserving scan*: the clustered order serves the sort; no reorder is performed.
#guard orderRows sortKey p42 = p42
#guard orderRows sortKey (p42.filter (test (tenantEq 42))) = p42.filter (test (tenantEq 42))

private def clusteredProvider : OrderProvider := fun rows keys =>
  if h : orderRows keys rows = rows then some (.clustered h) else none

#guard orderRows sortKey p42 = p42
#guard (clusteredProvider p42 sortKey).isSome
#guard orderedSlice clusteredProvider sortKey 0 (some 2) p42 ==
  [[.num 42, .num 20261001, .num 7], [.num 42, .num 20261001, .num 7]]
#guard orderedSlice clusteredProvider sortKey 1 (some 2) p42 ==
  [[.num 42, .num 20261001, .num 7], [.num 42, .num 20261002, .num 9]]
#guard orderedSlice clusteredProvider sortKey 0 none p42 == p42

-- *Ordered aggregation*: a `GROUP BY` on a prefix of the sort key is served streaming.
private def byTenant : Grouping := { keys := [.col 0], calls := [{ fn := .count }] }
private def byTenantId : Grouping := { keys := [.col 0, .col 2], calls := [{ fn := .count }] }

#guard orderSatisfiesGrouping sortKey byTenant == true
#guard orderSatisfiesGrouping sortKey byTenantId == false          -- `col 2` is not in the prefix
#guard orderSatisfiesGrouping (sortKey.drop 1) byTenant == false    -- `col 0` missing from order
#guard orderSatisfiesGrouping [] byTenant == false

#guard keyContiguousCheck (project byTenant.keys) p42 == true
#guard streamGrouping byTenant p42 == byTenant.run p42
#guard execGrouping .streamAgg byTenant p42 == byTenant.run p42
#guard (execGroupingWithMetrics .streamAgg byTenant p42).2.usedStream == true
#guard (execGroupingWithMetrics .streamAgg byTenant p42).2.usedFallback == false
#guard (execGroupingWithMetrics .streamAgg byTenant p42).1 == [[.num 42, .num 5]]

-- Negative control: an interleaved partition is *not* key-contiguous, so the streaming
-- path refuses it and falls back to `Grouping.run` (exact same rows).
private def nonContig : Table :=
  [[.num 42, .num 20261001, .num 7], [.num 43, .num 20261001, .num 3],
   [.num 42, .num 20261002, .num 9]]

#guard keyContiguousCheck (project byTenant.keys) nonContig == false
#guard streamGrouping byTenant nonContig != byTenant.run nonContig
#guard execGrouping .streamAgg byTenant nonContig == byTenant.run nonContig
#guard (execGroupingWithMetrics .streamAgg byTenant nonContig).2.usedFallback == true

-- Empty data and NULL keys.
#guard (part ([] : Table)).scan prefixPred == []
#guard keyContiguousCheck (project byTenant.keys) ([] : Table) == true
#guard execGrouping .streamAgg byTenant [] == []
#guard (part [[.num 42, .null, .num 1]] ).scan (.and (tenantEq 42) (dateGe 20261002)) == []

-- A distinct-key equality boundary must not be merged into the prefix range.
#guard ((part p42).scan (.eq (.col 1) (.lit (.num 20261001)))).length == 2

/-! ## 3. Proofs over the real production declarations -/

-- The prefix partition scan is exactly `List.filter` of the whole table (`Partition.scan_correct`).
theorem prefix_scan_exact :
    ([part42, part43] : List Partition).flatMap (·.scan prefixPred) =
      prefixRows.filter (test prefixPred) := by
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [part42.scan_correct, part43.scan_correct, ← List.filter_append]
  rfl

-- The suffix index on the surviving prefix partition is a verified exact index.
theorem suffix_index_matches :
    (EquiIndex.build [1] p42).Matches p42 :=
  EquiIndex.build_matches [1] p42

-- Ordered scan: the clustered access path needs no sorting pass, and it agrees with
-- `orderRows` for every offset/fetch slice (`Storage.orderedSlice_correct`).
theorem clustered_scan_ordered (offset : Nat) (fetch : Option Nat) :
    orderedSlice (fun rows keys =>
        if h : orderRows keys rows = rows then some (.clustered h) else none)
      sortKey offset fetch p42 =
    limitRows fetch ((orderRows sortKey p42).drop offset) :=
  orderedSlice_correct _ sortKey offset fetch p42

-- Narrowing is order preserving: restricting a prefix-clustered partition to a
-- sort-key-prefix filter keeps the composite order.
theorem prefix_filter_preserves_order {p : Row → Bool} (h : SortedBy sortKey p42) :
    SortedBy sortKey (p42.filter p) :=
  filter_preserves_sortedBy sortKey p p42 h

-- Streaming ordered aggregation is exactly equal to `Grouping.run` on the clustered
-- partition (`Physical.streamGrouping_eq_run`), for the sort-key prefix `byTenant`.
theorem stream_agg_eq_run :
    streamGrouping byTenant p42 = byTenant.run p42 :=
  streamGrouping_eq_run byTenant p42
    ((keyContiguousCheck_iff (project byTenant.keys) p42).mp (by native_decide))

-- The physical algorithm selector prefers `streamAgg` when the input is key-contiguous
-- and the price model charges for peak memory / startup.
private def aggCaps : AggCapabilities :=
  { prices := { work := 1, peakMemory := 10, startup := 10 }, inputKeyContiguous := true }
private def aggCapsUnordered : AggCapabilities :=
  { prices := { work := 1, peakMemory := 10, startup := 10 }, inputKeyContiguous := false }

theorem selected_stream_for_prefix_order :
    (selectAggAlgo {} aggCaps byTenant 5 1).algo = .streamAgg ∧
    (selectAggAlgo {} aggCapsUnordered byTenant 5 1).algo = .hashAgg := by
  refine ⟨?_, ?_⟩ <;> decide

/-! ## 4. Independent regression: explicit expected tables -/

private def expectedNarrowed : Table :=
  [[.num 42, .num 20261002, .num 9], [.num 42, .num 20261015, .num 11]]

private def expectedGroups : Table := [[.num 42, .num 5]]

theorem regression :
    -- narrowing drops the `tenant_id = 43` partition and the NULL-date row
    ([part42, part43] : List Partition).flatMap (·.scan prefixPred) = expectedNarrowed ∧
    -- the clustered order already satisfies `ORDER BY` on the composite key
    orderRows sortKey p42 = p42 ∧
    -- and it serves an exact ordered slice without reordering
    orderedSlice (fun rows keys =>
        if h : orderRows keys rows = rows then some (.clustered h) else none)
      sortKey 0 (some 2) p42 =
      [[.num 42, .num 20261001, .num 7], [.num 42, .num 20261001, .num 7]] ∧
    -- the sort-key prefix enables streaming aggregation with the exact group rows
    execGrouping .streamAgg byTenant p42 = expectedGroups ∧
    -- the non-contiguous counterexample falls back to the hash path with the same answer
    execGrouping .streamAgg byTenant nonContig = byTenant.run nonContig := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> native_decide

end SummonDB.Tests.Coverage.ColSortKeyPrefix
