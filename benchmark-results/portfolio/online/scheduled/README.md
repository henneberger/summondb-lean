# SF10 continuous workload with scheduled materialization

> Archived experiment. The commands and results apply to [the original revision](https://github.com/henneberger/summondb-lean/tree/f4811bd8c1f965870a6d2e0354ccb61836d596fb). The Python harness and workload-specific rewrites have since been removed.

All 156 answers matched. Direct DuckDB took **41.599 s** and the adaptive arm took **40.031 s** including result verification and worker shutdown. The adaptive arm used 3.8% less wall time.

![Foreground times](sf10.png)

## Foreground seconds by pass

Positive savings favor the adaptive arm. Foreground totals exclude checks between queries and final shutdown. A hit means a query read materialized state.

| Scope | Direct | Adaptive | Saved | Hits |
|---|---:|---:|---:|---:|
| 1 | 8.044 | 7.982 | +0.062 | 0 |
| 2 | 6.613 | 7.652 | -1.039 | 4 |
| 3 | 6.535 | 6.676 | -0.141 | 8 |
| 4 | 7.259 | 6.027 | +1.233 | 9 |
| 5 | 6.649 | 6.557 | +0.092 | 11 |
| 6 | 6.493 | 4.896 | +1.596 | 13 |
| All requests | 41.594 | 39.791 | +1.803 | 45 |
| TPC-H only | 39.100 | 38.752 | +0.348 | 25 |
| Calendar only | 2.494 | 1.039 | +1.455 | 20 |

## Interpretation

The 132 TPC-H requests accounted for 0.348 s of the 1.803 s foreground savings. The 24 added calendar requests contributed the other 1.455 s. These subsets shared a worker, so the split cannot predict an isolated TPC-H run.

The [earlier run](../README.md) served 81 requests from materializations and saved 4.94 s of wall time against its paired baseline. The scheduled run served 45 and saved 1.57 s. The second pass incurred less overhead, but reuse ramped more slowly. The last producer, for Q8, was published after request 156 and served no requests. Q10 never built. These are single runs with different timings. The comparison suggests investigating delayed admission before attributing the change to any one planner rule.

## Worker activity

The worker built 12 producers in 24 planning cycles. It paused new work in 9 cycles. Peak published state was 2.32 MiB under the fixed 128 MiB cap. Worker cursors recorded 21,188 cache hits and 0 misses.

## Foreground seconds by query across six passes

| Scope | Direct | Adaptive | Saved | Hits |
|---|---:|---:|---:|---:|
| Q1 | 2.675 | 1.168 | +1.508 | 4 |
| Q2 | 0.316 | 0.327 | -0.011 | 0 |
| Q3 | 1.640 | 1.666 | -0.026 | 0 |
| Q4 | 0.909 | 0.633 | +0.276 | 2 |
| Q5 | 1.655 | 1.170 | +0.485 | 3 |
| Q6 | 0.902 | 1.123 | -0.222 | 0 |
| Q7 | 1.704 | 1.506 | +0.198 | 2 |
| Q8 | 2.040 | 3.456 | -1.416 | 0 |
| Q9 | 4.276 | 5.389 | -1.113 | 0 |
| Q10 | 2.128 | 2.346 | -0.218 | 0 |
| Q11 | 0.250 | 0.387 | -0.137 | 2 |
| Q12 | 0.983 | 0.998 | -0.015 | 0 |
| Q13 | 4.093 | 4.213 | -0.120 | 0 |
| Q14 | 1.461 | 1.237 | +0.224 | 1 |
| Q15 | 1.000 | 1.253 | -0.253 | 0 |
| Q16 | 0.540 | 1.209 | -0.669 | 0 |
| Q17 | 1.855 | 2.029 | -0.173 | 2 |
| Q18 | 2.912 | 1.122 | +1.789 | 4 |
| Q19 | 1.430 | 2.167 | -0.737 | 1 |
| Q20 | 1.379 | 2.686 | -1.307 | 0 |
| Q21 | 4.330 | 1.775 | +2.555 | 4 |
| Q22 | 0.623 | 0.893 | -0.270 | 0 |
| monthly | 1.561 | 0.664 | +0.897 | 10 |
| annual | 0.932 | 0.375 | +0.558 | 10 |

## Method

One local HTTP run over a fixed Iceberg v3 snapshot. Each pass used 22 TPC-H templates plus four calendar queries. Binding vectors varied across passes. Direct DuckDB ran first. Each arm started with an independent empty 4 GiB cache_httpfs cache. The adaptive worker and foreground shared one database. Both arms exclude fixture setup. The host filesystem cache can persist between arms. This is a mixed workload outside official TPC-H reporting.

[Raw trace](sf10.json) · [Planner and setup](../README.md)

```sh
python tests/duckdb/portfolio_online.py "$SF10_FIXTURE" --http-mib 4096 --budget 134217728 --epochs 6 --output sf10.json
python tests/duckdb/portfolio_online_chart.py sf10.json
```
