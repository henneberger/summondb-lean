# Learning Iceberg materializations from completed queries

> Archived experiment. The commands and results apply to [the original revision](https://github.com/henneberger/summondb-lean/tree/f4811bd8c1f965870a6d2e0354ccb61836d596fb). The Python harness and workload-specific rewrites have since been removed.

The [40-pass continuous run](continuous/README.md) covers 1,040 unique requests and the updated scheduler. [Results and query breakdown](continuous/sf10.md).

See the [full scheduled run and per-query breakdown](scheduled/README.md) for measurements after the planner changes.

## Earlier run before scheduling changes

![Foreground time and reuse by pass](sf10.png)

All 156 results matched. Direct wall time was 40.50 s and adaptive wall time was 35.55 s. Foreground time was cumulatively lower by pass five. The worker built its first state from 18 completed requests and published it after request 20. Its cursors recorded 25,026 cache hits and zero misses. Peak published state was 7.20 MiB. This trace predates the direct-cost and per-producer feedback fixes described below.

## Planner diagnosis from the saved trace

The main cost is contention during warm-up. Of the 75 requests served directly in the adaptive arm, 29 completed between observation and publication of a job containing builds. These took 15.44 s against 7.46 s for their paired direct runs. The other 46 took 17.77 s against 15.32 s. These windows include planning and validation, so the difference cannot all be attributed to CPU competition. In particular, several slow requests completed outside the windows. The HTTP counters suggest investigating CPU, memory bandwidth and dispatch before increasing cache capacity.

| State | Worker build time | Paired foreground time saved on hits | Interpretation |
|---|---:|---:|---|
| Q18 rank runs | 544 ms | 1,896 ms | Strong early candidate |
| Monthly and annual summary | 417 ms | 1,514 ms | One build covers both consumers |
| Q1 daily totals | 638 ms | 1,513 ms | Strong early candidate |
| Q16 supplier exclusions | 9 ms | −318 ms | Residual joins and distinct counts dominate |
| Q2 and Q11 supplier lookup | 22 ms | −84 ms | Little work avoided |
| Q21 late supplier counts | 2,314 ms | 1,775 ms | High setup cost with late benefits |

Savings sum direct minus adaptive foreground times only for requests using the given producer ID. Build durations overlap foreground execution. Subtracting them again from wall time would double charge that work. The numbers are diagnostic observations from one run with different bindings, not independent estimates of causal benefit.

### Changes made after collecting the trace

The previous learner estimated a missing direct baseline as twice the average hit time. That guarantees an apparent benefit even for a slow residual once direct samples expire. Lean now retains a direct estimate for each active shape, prefers observations taken while the worker was idle, and associates measured reads with their producer ID. A new alternative still pays a conservative floor based on historical reads. A synthetic regression test checks that a slower materialization loses its route after direct observations leave the window. The worker also passed a focused HTTP publication and fresh-binding check.

### Scheduling and residual costs after the trace

[Online.lean](../../../SummonDB/Portfolio/Online.lean) now ranks independent joint winners by savings over the best available route per unit of setup time. Each cycle can admit one new build. A second solve keeps existing states eligible while other builds wait. At least two recent direct observations during construction with combined latency more than 25% above their uncontended estimate pause new work for that cycle. Only uncontended direct observations establish a baseline. If none are available the planner waits. The worker marks construction at the beginning and end of each request, so short builds entirely inside a request can go undetected.

The join reader estimate adds scan-equivalent work for retained grouping, sorting, distinct and join operators in the supported SQL. An unmeasured join route needs at least 5% estimated headroom. These weights and the pause threshold are heuristics. They do not measure CPU contention or price each physical operator individually.

[CustomerRevenue.lean](https://github.com/henneberger/summondb-lean/blob/f4811bd8c1f965870a6d2e0354ccb61836d596fb/SummonDB/Portfolio/CustomerRevenue.lean) offers a Q10 producer grouped by orders file, month and customer key. The invariant return filter is applied before summation. Customer and nation joins, final grouping and the top 20 stay in the reader. This preserves dimension multiplicities and avoids truncating individual months. A partial month, a changed return flag or a changed lineitem snapshot cannot use the old result. Estimated SF10 size is about 100 MiB under the half-orders and 14 bytes per group assumptions. Actual size and speed remain unmeasured.

### Offline diagnostic

Replay the saved observations without executing the workload or constructing any producer.

```sh
python tests/duckdb/portfolio_replay.py "$SF10_FIXTURE" benchmark-results/portfolio/online/sf10.json
```

The replay used 19 historical decision points. It admitted the shared calendar summary first and Q1 next, paused five times and ended with 11 states. Q16 stayed direct. Q10 was eligible but still waiting at the last decision. This diagnostic assumes immediate publication, estimated sizes and full cache residency. It infers busy periods from the original build windows and reuses the original latencies and hit labels even when the simulated portfolio differs. Consecutive pauses reflect the original workload. This cannot predict revised wall time.

The SF10 fixture records 1,999,828 distinct part names among 2,000,000 rows. A whole-name dictionary for Q9 and Q20 would eliminate only 172 repeated names and still require key postings. A future candidate could index token prefixes with exact residual LIKE checks, provided it also covers matches inside words. Q3 and Q15 remain direct. Their high-cardinality date and supplier keys need a size estimate before admission.

## What the worker learns

The foreground starts with an empty portfolio. After six completed requests, and at intervals of at least six completions when the worker is free, it sends the latest 96 completed queries to Lean. The planner groups DuckDB syntax trees with literals removed and requires two observations per shape in that window. The worker never gets future SQL. Observed frequency and execution times inform a bounded joint search across rollups, rank runs, bitmaps and join indexes. The search charges for construction, models the next window from past demand and drops expired shapes. Measured read time provides a floor for competing estimates so an optimistic new estimate cannot repeatedly displace a working summary.

The monthly and annual queries ask for different measures and change their date ranges and return flags. They share a status test. Lean intersects supported top-level string equalities across the observations of both shapes and offers a filtered producer alongside a general one. The selected producer stores the following per file.

```sql
SELECT filename, l_shipdate, l_linestatus, l_returnflag,
       count(*), count(l_discount), sum(l_discount), sum(l_extendedprice)
FROM units_lineitem
WHERE l_linestatus = 'F'
GROUP BY 1, 2, 3, 4
```

Dates remain at day grain because a new range can split a month. Each reader reapplies its predicates and rolls up to month or year. The annual average uses the total sum and non-null count. A changed status cannot read the filtered producer. When the history contains different statuses, the planner can build the broader summary. Without date predicates, the temporal rule can use the finest requested calendar grain. This rule handles a restricted single-table SELECT over lineitem or orders. The other rules recognize supported TPC-H patterns.

## Execution and limits

- The materialized Parquet payload has one **128 MiB** cap across the entire portfolio, checked again using actual compressed sizes before publication. Staging, leased old files, execution memory and the raw HTTP cache are separate.
- Each arm starts a fresh database and its own empty 4 GiB in-memory `cache_httpfs` cache, with 512 KiB blocks. Both use the same local HTTP range server implementation for manifests and data. The metadata JSON is pinned locally. The worker shares the adaptive foreground cache through a second cursor. It requires a resident block from every active input file before building. This cannot guarantee every needed column is cached.
- One worker builds privately, validates file identity, schemas and budget, and swaps the manifest and routes together. One foreground cursor holds a lease through result fetching. The dispatcher checks the current bound query and producer identity before serving a hit. The benchmark surfaces build errors and fails on changed immutable pins.
- This run holds an unpartitioned, delete-free Iceberg v3 snapshot fixed. It measures workload adaptation. Live catalog polling, remote object-store latency and multi-client scheduling remain untested. The separate portfolio transition tests exercise file reconciliation and delete invalidation.
- This is a local SF10 workload using DuckDB's TPC-H catalogue and seeded substitutions, outside official TPC-H reporting. Each template receives six distinct binding vectors. Additional calendar requests exercise cross-query synthesis. Each pass uses the same query order. The direct arm runs first. The operating system file cache can persist between arms. Wall time includes stream generation, adaptive answer checks and worker shutdown, excluding fixture setup and binding. Individual foreground times include execution and fetching, plus adaptive parsing and dispatch. Comparisons check ordered rows, duplicates, column names and types with a 1e-12 floating-point tolerance.

## Reproduce

Use the portfolio Python environment with DuckDB 2.0.1, fastavro and the Iceberg, TPC-H and community cache_httpfs extensions installed. Use the original-layout SF10 fixture with catalog_evidence.json. Run from the repository root.

```sh
lake build SummonPortfolio icebergPortfolio
python tests/duckdb/portfolio_online_test.py
python tests/duckdb/portfolio_online.py "$SF10_FIXTURE" --http-mib 4096 --output sf10.json
python tests/duckdb/portfolio_online_chart.py sf10.json
```

The chart requires rsvg-convert. The [trace](sf10.json) records individual foreground times, state IDs, worker publication points, build SQL, payload sizes and cache counters. Worker scheduling and measured costs can change later decisions.
