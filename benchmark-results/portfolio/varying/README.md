# Different parameters on every pass

> Archived experiment. The commands and results apply to [the original revision](https://github.com/henneberger/summondb-lean/tree/f4811bd8c1f965870a6d2e0354ccb61836d596fb). The Python harness and workload-specific rewrites have since been removed.

**SF10 took 20.74 seconds with SummonDB and 25.09 seconds with direct DuckDB**, a 1.21× overall speedup. Both arms ran all 22 queries with four distinct parameter vectors per query. All 88 results matched. The initial pass took 14.24 s versus 6.40 s direct. The small cumulative lead after pass three is within normal timing variation. By pass four, reuse had saved 4.35 s.

[Query chart](tpch-sf10-queries.png) · [Cumulative chart](tpch-iceberg.png) · [Refresh tests](transitions.txt)

| Run | Min roots using state | Peak published B | Setup ms | Direct ms | Residual ms | Direct total ms | Portfolio total ms | Total speedup | Break-even pass |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| [sf1-joint](sf1-joint.json) | 18 | 1,188,746 | 1,857 | 846 | 306 | 3,401 | 3,100 | 1.10× | 4 |
| [sf1-independent](sf1-independent.json) | 18 | 1,345,982 | 1,862 | 845 | 294 | 3,384 | 3,052 | 1.11× | 4 |
| [sf10-joint](sf10-joint.json) | 18 | 8,918,534 | 12,752 | 6,279 | 1,981 | 25,088 | 20,737 | 1.21× | 3 |
| [sf10-independent](sf10-independent.json) | 18 | 10,222,432 | 12,987 | 6,215 | 1,945 | 24,915 | 20,779 | 1.20× | 4 |

The table reports medians for direct and residual execution. Setup sums planning, state construction, revalidation and publication across **all** passes. Totals include common fixture binding. The portfolio total also includes metadata checks before each pass. Comparing independent and joint admission shows a reduction in compressed bytes with sharing and little difference in total latency.

## State used by the SF10 joint run

All 15 structures were built in the first pass. All 15 had unchanged producer identities and zero rebuilds on the next three. No other pass's bindings are sent to the planner. The [Lean planner](../../../SummonDB/Portfolio/Iceberg.lean) considers only producers designed to serve a range of bindings in this workload mode. It knows the remaining pass count. DuckDB executes the generated SQL. The portfolio entry point is separate from the single-root physical lowerer.

| Consumers | Retained structure and read operation |
|---|---|
| Q1, Q4–8, Q12, Q14, Q21 | [Rollups](https://github.com/henneberger/summondb-lean/blob/f4811bd8c1f965870a6d2e0354ccb61836d596fb/SummonDB/Portfolio/Rollup.lean) keep the dimensions used by later filters. For example, Q6 keeps year, quantity and discount. Q8 retains both region and supplier nation for the ratio. |
| Q2, Q11, Q20 | A shared [supplier and nation lookup](https://github.com/henneberger/summondb-lean/blob/f4811bd8c1f965870a6d2e0354ccb61836d596fb/SummonDB/Portfolio/JoinIndex.lean) preserves join multiplicities and serves different region and country tests. |
| Q13, Q22 | One customer-keyed index stores valid order counts and exclusions for the 16 supported word pairs. The presence of a key also answers the unfiltered existence check. |
| Q16 | Supplier exclusions retain NULL semantics for NOT IN. |
| Q17 | [Factorization by part](https://github.com/henneberger/summondb-lean/blob/f4811bd8c1f965870a6d2e0354ccb61836d596fb/SummonDB/Portfolio/Bitmap.lean) evaluates the correlated average before attaching brand and container. The retained groups cover all brands and containers. |
| Q18 | [Ranked runs](https://github.com/henneberger/summondb-lean/blob/f4811bd8c1f965870a6d2e0354ccb61836d596fb/SummonDB/Portfolio/Rank.lean) by orders file and quantity band support thresholds at least 300. The reader checks partial bands and merges overlapping groups before applying the final limit. Changes to lineitem or customer invalidate all runs. |
| Q19 | [32-bit predicate masks](https://github.com/henneberger/summondb-lean/blob/f4811bd8c1f965870a6d2e0354ccb61836d596fb/SummonDB/Portfolio/Bitmap.lean) index all supported quantity windows across the three container classes. Brand and window choices are applied during the read. |
| Q3, Q9, Q10, Q15 | Direct execution. No eligible parameter-independent producer was admitted. |

The cap is 128 MiB (134,217,728 bytes) of published compressed payload. The measured joint SF10 payload was 8,918,534 bytes plus 67,124 bytes of metadata. The benchmark process peaked at 3,368,009,728 bytes RSS. DuckDB had a separate 4 GB memory limit and 1 GB spill limit. These figures cover local SF10 runs. They do not establish resource use at multi-TB scale.

## Method and limits

[The seeded generator](https://github.com/henneberger/summondb-lean/blob/f4811bd8c1f965870a6d2e0354ccb61836d596fb/tests/duckdb/portfolio_bindings.py) uses local substitution domains for DuckDB 2.0.1 and seed 20261221. Each full vector is unique within its query. Individual values can recur. Four passes exhaust the four Q18 thresholds. This is an unaudited workload using the installed SQL catalogue, not official qgen streams. The JSON files contain the substitutions, timing pairs in query order, published program digests, budget estimates and per-pass reuse decisions.

The [driver](https://github.com/henneberger/summondb-lean/blob/f4811bd8c1f965870a6d2e0354ccb61836d596fb/tests/duckdb/portfolio.py) alternates engine order by query and pass. Timers include fetching. Comparison checks result names, types, order, row counts and multiplicity, using 1e-12 relative and absolute tolerances for floating-point values. Both engines read the same immutable, unpartitioned Iceberg v3 snapshots with four threads. File caches may be warm. Data changes and repeated idle reads are tested separately. The [transition suite](https://github.com/henneberger/summondb-lean/blob/f4811bd8c1f965870a6d2e0354ccb61836d596fb/tests/duckdb/portfolio_test.py) includes real deletion vectors and a simulated append with overlapping order keys, changed limits and alternate ranking.

These producers cover the supported TPC-H template domains. Arbitrary SQL and unbounded new predicates are outside the adapter. The execution path uses a serialized publisher. Whole-table support indexes and joined dependencies may require a full refresh. No background catalog watcher or concurrent update benchmark is included.

## Reproduce

Use the fixture and Python setup in the [original experiment](../README.md). Run from the repository root with the DuckDB 2.0.1 iceberg and tpch extensions available.

```sh
export PYTHON=.lake/build/portfolio-env/bin/python
tests/duckdb/bench_portfolio.sh .lake/build/duckdb-test/tpch-iceberg-v3 \
    .lake/build/duckdb-test/sf10-*/iceberg .lake/build/portfolio-results
```

The driver defaults to the 128 MiB cap. For a single run use `"$PYTHON" tests/duckdb/portfolio.py FIXTURE --budget 134217728 --seed 20261221 --output result.json`. The two chart scripts under tests/duckdb read the varying directory and use rsvg-convert.
