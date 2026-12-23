# Joint streaming optimization of the 22 TPC-H roots on Iceberg

The useful common work is mostly at the scans. Normalize joins before deciding what to share. Derive small persistent summaries separately from the choice to run an operator incrementally. A plan with fewer nodes can retain much more data.

## Experiment

The [probe](../tests/duckdb/StreamProbe.inc) imports all 22 saved SF10 Iceberg input trees into one Lean DAG in query order. The [ordinary benchmark](../tests/duckdb/Main.lean) binds a single root, suppresses most streaming rules and requests no streaming aggregates. This probe uses its private decoder and correlation/CTE binding, then takes a separate path. It identifies the eight original tables using their unique fixture row-count and full type signatures. This shortcut is valid only for this fixture. It cannot establish Iceberg identity or equivalence between layouts.

The raw variant goes straight to certified scan and producer consolidation. The normalized variant first runs pred.pushdown-join, pred.split-inner-join and join.cross-to-inner jointly, without physical search. After consolidation and compaction, both variants run the standard registry filtered to the stream and materialization families, with streaming aggregates enabled and physical search available. This is a targeted width-one search. It cannot establish global optimality. The update scenario assumes ten batches and 100 signed changes per input, with maintenance priced at 64, the same as work. Default execution pricing gives maintenance zero weight. These are sensitivity settings, not calibrated workload observations.

From the repository root with the benchmark Lean modules built and one matching original-layout capture, run

```sh
set -- .lake/build/duckdb-test/sf10-*/bench-plain-v3/.lake/build/duckdb-test
test "$#" = 1 || exit 1
bash tests/duckdb/stream_probe.sh "$1"
bash tests/duckdb/stream_probe.sh "$1" normalize
bash tests/duckdb/stream_probe.sh "$1" normalize stats
```

The stats option reads the eight consistent column profiles from the captured .stats files, including NDVs, widths and bounds. The capture omits samples. Neither variant uses file manifests, snapshot identities, PK/FK proofs or alternative layouts. The test measures plan structure and small signed transitions. It does not execute an SF10 continuous job.

## Why the current rules stop here

* [Multiroot consolidation](../SummonDB/Optimizer/MultiRootSharing.lean) finds repeated producers. With the imported filter-over-product shape, a common producer can be an enormous unfiltered product. Preserve per-consumer predicates and column demands when pricing shared scans. One logical source need not become a single physical pass over all columns.
* [Materialization reuse](../SummonDB/Rules/Materialization/Reuse.lean) looks for existing spools. The summary rule matches a scalar call against that call plus count. The tile rule expects explicit grouping sets. Neither synthesizes per-file state from ordinary TPC-H aggregates. No persisted views were seeded.
* [DBSP aggregate support](../SummonDB/Stream/DBSP/Totals.lean) accepts unordered, non-distinct count, sum and average. MIN, MAX and distinct require regrouping here. [DBSP trace state](../SummonDB/Stream/DBSP/Trace.lean) holds input snapshots and per-node snapshots. [Indexes](../SummonDB/Stream/DBSP/Index.lean) include row buckets alongside summaries. A keyed label alone gives no bound on retained bytes.
* [Update pricing](../SummonDB/Optimizer/Objective.lean) applies one change count and uses both full input cardinalities to price incremental inner joins. Execution can use indexed probes. Missing key selectivity, actual changed sides, file churn and retained bucket size can change the choice. Do not use the printed materialization charges as storage estimates. Intermediate product estimates already dwarf the source data.
* [Mode selection](../SummonDB/Stream/DBSP/Plan.lean) turns a selected inner hash join into a full refresh. Outer, semi, anti, correlated and sorting operators also fall back. Even when signed propagation is incremental, ordered reads can force evaluation upstream.

## Results

The [raw trace](iceberg-streaming-sf10/raw.txt) and [normalized trace with statistics](iceberg-streaming-sf10/normalized-stats.txt) include every root, shared producer, physical choice and signed test. Each passed 154 root comparisons across seven batches. The intermediate row-count normalization run was used for plan comparison.

The input contains 371 reachable operators and 87 scan occurrences after binding. The same logical lineitem source reaches 17 queries. All three searches selected eight source nodes. Counts below include each reachable node once. An arrangement counts a distinct producer and key list requested by the DBSP trace, independent of its cardinality.

| Metric | Raw, row counts | Normalized, row counts | Normalized, column stats |
|---|---:|---:|---:|
| Live after consolidation | 190 | 239 | 239 |
| Live after search | 178 | 205 | 238 |
| Used by multiple roots | 27 | 17 | 17 |
| Cross products | 36 | 3 | 3 |
| Full inner hash refreshes | 0 | 20 | 48 |
| Keyed aggregates | 25 | 25 | 25 |
| Regrouped aggregates | 3 | 3 | 3 |
| Aggregates shared across roots | 0 | 0 | 0 |
| Arrangement requests on live producers before final compaction | 28 | 72 | 28 |

Raw consolidation shares nine Cartesian products across roots. Normalization leaves three such products in Q2, Q8 and Q9. With statistics, the 17 cross-root producers comprise eight scans, seven projections, a Q17/Q21 filter and a Q4/Q21 calc. No join result crosses roots. Initial rule offers that changed the compact consolidated graph came only from mat.stream-semijoin (three) and stream.calc-fuse (13 raw or 35 normalized). These counts describe the initial graph. Later candidates may have different matches.

**Coverage with column statistics** is 155 incremental nodes, three partial and 80 full refreshes. The 80 consist of 48 inner hash refreshes, 23 sorts or limits, three semi joins, three anti joins, two correlations and one outer join. Q6 and Q19 are the only roots with entirely incremental signed paths. Q19 still depends on both input relations. Q1's only fallback is sorting the tiny output. Q14 has one hash refresh. Counting nodes alone hides the difference between sorting four rows and refreshing a fact join.

| Queries | Remaining work with column statistics |
|---|---|
| Q1, Q6 | Keyed reductions. Finish Q1 order on read. |
| Q2, Q15, Q16 | Regroup for minimum cost, maximum revenue or distinct suppliers. All three also contain hash refreshes. |
| Q3, Q5, Q7–Q12, Q14, Q17 | At least one full inner hash refresh per root. Cost indexed deltas against rebuilding the affected side. |
| Q4, Q21 | Correlations survive. Try per-order existence counts and late-supplier multiplicities. |
| Q13 | Outer join needs zero-match transitions. |
| Q18, Q20, Q22 | Semi or anti membership needs first/last-match handling. Q18 and Q20 also refresh hash joins. |
| Q19 | Incremental inner join and keyed reduction. Measure retained inputs before admitting state. |

## Small signed tests

The probe compacts the selected DAG, remaps physical decisions, attaches arrangements using inferred widths, then compares each root's maintained bag with fresh evaluation of its original bound tree. It also asserts the exact changed-root set. Raw selection leaves 12 unreachable slots, and the column-statistics variant leaves one. The trace would visit those slots if given the untrimmed graph.

Two lineitems and one part were sampled from the SF10 Iceberg tables. Start with empty relations. The first line qualifies for Q6. The second line matches a promotional part in Q14's date window.

| Signed input | Changed roots | Observation |
|---|---|---|
| Insert first line | Q1, Q6 | Q6 equals 1541.883 |
| Empty batch | None | Same Q6 result |
| Retract first line | Q1, Q6 | Q6 becomes NULL |
| Insert second line and part together | Q1, Q14 | Q14 equals 100 |
| Retract part alone | Q14 | Q14 becomes NULL |
| Restore part alone | Q14 | Q14 returns to 100 |
| Retract both | Q1, Q14 | Q14 becomes NULL |

An empty batch producing no changes does not show that maintenance was skipped. The trace traverses the graph even with empty input. These tests exercise three nontrivially changing roots and bag equality, without certifying output order, every join path or Iceberg delete resolution.

## What to add next

1. **Skip work at the snapshot boundary.** Resolve a pinned dependency vector and complete live-file inventory through the Iceberg reader. Compare file occurrences including schema mappings, data sequence and effective equality, position and vector deletes. If unchanged and fully covered, return the published generation without calling DBSP.step. On a changed generation, mark affected sources and their dependent subgraphs. An unresolved catalog read means unknown freshness.
2. **Generate aggregate candidates across the 22 roots.** Start with a single projected lineitem reader feeding separate Q1 and Q6 partials. Share decoding while preserving each filter. Merge each cached contribution exactly once alongside freshly computed contributions. Q14 needs part dependency tracking, as the part-only test demonstrates. See the [measured file grains](../iceberg-materializations.md).
3. **Choose retention independently of execution.** Offer recompute, file summary, keyed map and full arrangement alternatives. Price marginal avoided work, per-source change frequency, file replacement fanout, index bytes and peak memory under a hard cap. Keep raw rows in Iceberg wherever a bounded reduction suffices. A default snapshot of every live node defeats this goal.
4. **Prove coverage under change.** Remove departed contributions and replace changed leaves atomically, including delete-only changes. Require disjoint visible coverage, compatible bound expressions and an exact merge law. Rebuild uncertain leaves. Compare all 22 roots against fresh Iceberg execution after append, replacement, compaction, delete-only commits, rollback and interrupted refresh before enabling persistent reuse.
