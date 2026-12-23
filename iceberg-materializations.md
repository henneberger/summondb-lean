# Small reusable state for all 22 TPC-H roots on Iceberg v3

Start with **a catalog of exact file contributions and a bounded multiroot execution plan**. Keep base rows in Iceberg. Persist narrow reductions that survive the next refresh. Share expensive joins, key sets and wide scans only while their consumers run. For a fixed dashboard, also consider a small final result keyed by the complete snapshot vector. It is cheap to serve but generally cannot repair itself after changes. Measure that case separately.

## What the SF10 fixtures say

I ran [the state probe](tests/duckdb/iceberg_state.sql) with DuckDB 2.0.1 on three Iceberg layouts, each with four files and 59,986,052 visible lineitems. Counts are **file × group** entries, before merging across files. The probe checks Q1's exact sums, counts and average inputs and Q6's revenue against direct Iceberg scans. Both checks passed on all layouts. Q15 and Q18 are cardinality probes only.

| Layout | Q1 fixed cutoff | Q1 daily | Q6 daily, fixed discount and quantity | Q15 supplier, fixed quarter | Q18 order |
|---|---:|---:|---:|---:|---:|
| Original | 16 | 15,268 | 10,104 | 398,110 | 15,000,068 |
| Ship date | 8 | 3,821 | 2,529 | 100,000 | 16,153,451 |
| Yearly | 11 | 5,473 | 3,621 | 100,000 | 16,150,092 |

At an illustrative 96 bytes per Q1 daily group and 24 per Q6 daily group, the ship-date pair costs **427,512 bytes** before indexing, lineage and storage overhead. At 24 bytes per key and sum, Q18 alone takes about 370 MiB on that layout. Even one entry per order at SF1000 would take 36 GB for 1.5 billion orders. Actual fragmentation, encoding, hash overhead and compression must be measured. The daily group count depends on file overlap, so multiplying the SF10 daily counts by scale factor is unreliable.

Choose one existing equivalent layout per contribution. Don't add a 2 GiB copy to save a few thousand groups. Ship-date order helps date locality and splits some orders. Different physical copies have different identities. Never add their contributions together. The [layout benchmark](benchmark-results/iceberg-layouts-sf10.md) also shows why projected scan bytes alone cannot predict join performance.

To reproduce, from the repository root with a single matching SF10 fixture and the benchmark CLI on PATH, run the following for each of iceberg, sorted and yearly.

```sh
layout=sorted
set -- .lake/build/duckdb-test/sf10-*/"$layout"/lineitem/metadata/*.metadata.json
test "$#" = 1 && duckdb -no-agent -bail -list -cmd "SET VARIABLE md='$1'" :memory: < tests/duckdb/iceberg_state.sql
```

## Initial portfolio

Extract candidates from bound expressions across roots. The query numbers below describe consumers, never matching rules. Choose either the fixed or flexible grain when one subsumes the other.

* **Q1** — group by file, ship day, return flag and line status. Keep row count and sums of quantity, extended price, discounted price, taxed discounted price and discount. Share count only with verified non-null inputs. For one fixed cutoff store only qualifying groups per file. Another option on sorted files is a whole-file aggregate by flag and status plus raw scans of boundary files. Compare its boundary cost with daily state.
* **Q6** — sum extended price times discount by file and ship day after filtering discount and quantity. One scalar per file suffices for the fixed query. New date ranges can use the daily series. New discount bounds or quantity thresholds usually require another scan. Q1 loses the joint distribution and cannot answer Q6.
* **Q14** — for repeated requests, store promo numerator and joined denominator by file and month with the part classification dependency. Use the exact CASE expression. Q1 net revenue supplies the denominator only under a proven total, exactly-one matching part join and compatible null semantics. Rebuild joined contributions when part changes unless narrower impact is established.
* **Q15** — share one supplier reduction between the maximum and tie lookup. Merge all file totals before taking the maximum. Keep quarter × file × supplier only if it earns its space. For append-heavy loads a single global supplier map plus a rebuild on removal can be cheaper.
* **Q2, Q11, Q16** — share narrow supplier, nation and region lookups where compatible. Keep Q2 minimum cost by part with ties recovered by a second probe, Q11 part values and global threshold, and Q16 exact distinct supplier sets within the batch. Do not sum per-file distinct counts.
* **Q3, Q5, Q7, Q8, Q9, Q10** — share projected order/customer geography, part and supplier filters and compatible lineitem revenue expressions. Stream through each root's own date and join conditions. For frequent Q5/Q7/Q8/Q9 variants try small post-join nation/year reductions guarded by all dimension and fact dependencies. Q9 needs part-supplier cost. Keep Q3 and Q10 global ranking after merging.
* **Q4, Q12, Q21** — share receipt/commit comparisons and order-key routing. Q4 tests existence once per order. Q12 counts qualifying lines by mode and priority. Q21 needs a different supplier and no different late supplier, preserving qualifying line multiplicity. A single late flag loses information.
* **Q13, Q22** — share customer-key routing. Q13 needs filtered order counts including customers with zero matches. Q22 needs unfiltered order existence and a separate positive-balance average over eligible phone prefixes. Keep the latter as sum/count per customer file. Rebuild the two order predicates independently.
* **Q17, Q18, Q20** — restrict Q17 by eligible part before computing part averages, Q20 by part, supplier and ship window before pair sums. Q18 streams complete orders where certified or hash partitions and merges partials before HAVING. Spill bounded batches, then probe qualifying keys. Avoid durable per-order maps by default.

This covers all eight tables. Tiny nation and region maps can remain resident. Treat supplier, part, partsupp, customer and orders as scale-dependent. A dimension change can fan out to every fact file. For volatile dimensions, prefer single-table state and a fresh join. A fixed-size final output does not bound its maintenance cost.

## Safe substitution

For a pinned target, enumerate the active scan tasks. Assign each visible row occurrence to exactly one cached contribution or fresh scan per root. A partition is a useful rollup and scheduling unit. Its value alone cannot identify its contents.

1. Key the computation by canonical bound filter, grouping expressions, measures, stable field IDs, types, decimal scale, null and overflow rules, relevant session settings and policy scope. Check structural equality after hash lookup. Bind join inputs to their own dependency vectors.
2. Key each leaf by table UUID, immutable file identity, range if subdivided, spec and partition tuple, data sequence, relevant schema/default mapping and resolved delete context. Include deletion vector location, offset and length where applicable. Keep snapshot and ref in the coverage manifest. Reuse across snapshots requires proving the same visible input. Fragment indices, filenames alone and modification times are inadequate.
3. Prove each requested domain is a disjoint union of complete groups plus any fresh residual. For a September sum, use an August–September file total only if every contributing row qualifies. Otherwise select September daily groups or scan the boundary. Bounds can prove exclusion or inclusion with correct null handling. Ordinary Iceberg metrics do not supply arbitrary sums.
4. Merge exact, overflow-safe accumulators. Preserve non-null counts for nullable measures, group presence and an explicit completed-empty marker. Finalize empty SUM as NULL, COUNT as zero and AVG once from total sum and count. Re-merge remaining children for MIN/MAX after withdrawal. For unsupported floating-point order, overflow, distinct, ordering or tie semantics, use the original plan.
5. At execution validate coverage against the pinned scan. On uncertainty scan uncovered units, or replan the affected root if disjointness is unknown. Publish complete generations atomically with compare-and-swap. A retry replaces the same leaf. Keep old generations while readers hold leases.

## Refresh and idleness

Follow the [Iceberg scan and delete rules](https://iceberg.apache.org/spec/). Use the Iceberg reader to resolve applicability. Position deletes and deletion vectors can affect equal data sequence numbers. Equality deletes require strictly older data and can be global. A superseding vector replaces covered position deletes. Never subtract delete record counts from a sum.

| Change | Action |
|---|---|
| Same pinned dependencies | Serve complete coverage. Missing leaves remain work even if the head is unchanged. |
| Append | Diff the resolved live sets. Build added leaves and merge once. Reuse unchanged leaves only after checking delete applicability. |
| Delete added, removed or replaced | Recompute affected live files with all applicable deletes. Widen to partition or table if impact is unknown. A delete can change a leaf without changing its data path. |
| Overwrite, compaction or removal | Drop departed leaves and build replacements. Keep a whole rollup through a rewrite only with proof of identical visible bags and a valid future repair strategy. |
| Rollback, branch switch, expired history, spec or schema change | Reconcile the complete target inventory and semantics. Reuse proven matches. Fall back to target scans if necessary. Snapshot IDs are opaque. |

The SF10 evo_orders fixture illustrates replacement. The old file has 100 rows totaling 15,195,491.02 in order price. The next snapshot has one different file with 150 rows totaling 21,780,095.28. The old contribution must leave. A net increase of 50 rows says nothing about which file to reuse.

Track three independent signals.

* **Caught up** means a catalog check resolved the target vector, every required unit has verified coverage, the generation is published and no work for it is pending, running or awaiting retry. Recheck heads after publication for a latest-read service. Report the observed vector and last successful check time. A silent notification stream, old ship date or failed poll proves nothing. Use events to wake workers and periodic reconciliation to catch missed events. Pin coordinated batch versions if cross-table consistency is required.
* **Spare capacity** means foreground latency, CPU, I/O and memory are within configured budgets and no foreground queue is waiting. Run speculative builds in cancellable file-sized units with bounded concurrency. Pause on pressure. Let foreground scans fill missing leaves when already reading the columns.
* **Cold state** means low expected future savings. Track hits, last use, refresh frequency and avoided reads per byte with decay. Evict unpinned cold leaves first. An idle writer does not make old partitions immutable.

For many files, pack leaves into indexed blocks and keep only hot blocks and upper rollups in RAM. Use a bounded fanout tree for small aggregations if merging every leaf is expensive. Rebuild changed paths. Avoid duplicating high-cardinality maps at each level. If leaf metadata dominates, keep a coarser block and accept rescanning its remaining files on removal.

## Planner experiment

[MultiRootSharing](SummonDB/Optimizer/MultiRootSharing.lean) already covers scan, predicate, projection, runtime filter and scalar aggregate sharing. Extend candidate discovery to grouped partials. [MultiRoot accounting](SummonDB/Cost/Accounting/MultiRoot.lean) provides producer and consumer costs. Compare marginal saved execution time across the whole root set after existing sharing, less build, validation, refresh, read and merge costs over the same horizon. Rank positive savings per retained byte under separate durable, peak RAM and spill budgets. Recompute marginal savings after each selection. Keep selective scans separate when a union would defeat pruning.

[VersionedIncremental](SummonDB/Optimizer/VersionedIncremental.lean) supplies reuse and compensation patterns. [Iceberg subdivision construction](SummonDB/Adapters/Iceberg/Subdivision.lean) uses positional indices. Introduce stable provenance before using those across runs. [FileDecimalSum](tests/duckdb/file_sum.hpp) exploits certified file-local groups during execution. General partials need a cross-file merge. Use the [conditional evidence contract](iceberg-cardinality.md) for snapshot-dependent substitutions.

First compare independent scans, shared execution alone, fixed Q1/Q6 leaves, daily leaves, then optional Q14/Q15 on the same pinned inputs. Run all 22 cold, warm, with shifted parameters and after changes. Compare against fresh Iceberg execution including duplicate rows, NULLs and ties. Exercise append, overwrite, delete-only, changing dimensions, rollback, lost events and interrupted publication. Record planning and catalog latency, build time, bytes read/written, resident and serialized bytes, peak spill, refresh lag, hit coverage and total batch time. Report maintenance separately from query latency. The probe establishes grain and arithmetic feasibility only. Persistent reuse, change handling and runtime savings remain untested.
