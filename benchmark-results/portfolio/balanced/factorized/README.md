# Iceberg factorization

> Archived experiment. The commands and results apply to [the original revision](https://github.com/henneberger/summondb-lean/tree/f4811bd8c1f965870a6d2e0354ccb61836d596fb). The Python harness and workload-specific rewrites have since been removed.

The Lean planner enumerates choices before charging for storage and scheduling construction. The default allows both specialized summaries and generic factors. Run the three policies independently to see which choices the cost model makes. They have separate off arms, so differences across runs include cache and timing variance.

## Measured serving times

Each policy used the full SF1 Iceberg fixture, 22 templates and four distinct parameter vectors per template. Every on result matched its off result. Setup used unmodified catalogue SQL plus the mean observed cost by shape. Both arms used independent cache_httpfs caches. Each measurement is one off/on pair, so small differences may be noise.

| Eligible publications | Off | On | Ratio | Setup | Live state | Reads |
|---|---:|---:|---:|---:|---:|---:|
| [Generic factors](generic/sf1.md) | 3.754 s | 3.574 s | 1.05× | 1.50 s | 9.22 MiB | 8/88 |
| [At least two selected consumers](shared/sf1.md) | 3.673 s | 3.437 s | 1.07× | 1.85 s | 0.94 MiB | 21/88 |
| [All candidates](unrestricted/sf1.md) | 3.722 s | 1.727 s | 2.16× | 8.33 s | 19.26 MiB | 66/88 |

The [earlier generic run](before-repricing/sf1.md) selected two factors for Q10. On four requests the pair took 805 ms versus 415 ms direct. It retained almost all the rows and still had to join them. The pair now pays the same residual work charge and minimum predicted savings as a single join factor. The new generic run selected Q1 and Q6 only. The shared policy draws on specialized rules as well. The unrestricted result includes single-template summaries. None of these timings includes refresh latency.

The [two-sided regression](https://github.com/henneberger/summondb-lean/blob/f4811bd8c1f965870a6d2e0354ccb61836d596fb/tests/duckdb/portfolio_joint_factors_test.py) checks shared selection, a new literal, invalidation on either input, append and withdrawal. [Scratch admission](../../../../tests/duckdb/FactorScratch.lean) checks the low-cardinality bridge that caused an earlier generic build to spill.

## What is reusable

For an inner join on k with a grouped sum of y.v, two possible components are

```sql
SELECT filename, k, g, count(*) AS copies
FROM units_x GROUP BY filename, k, g
```

```sql
SELECT filename, k, sum(v) AS total, count(v) AS valid, count(*) AS copies
FROM units_y GROUP BY filename, k
```

A reader joins these outputs on k, applies the current bounds on the retained keys, and groups by g. It sums x.copies × y.total for revenue, x.copies × y.valid for the non-null count, and x.copies × y.copies for the row count. A filter on v requires retaining v or proving the filter is already enforced. The compiler restores aggregate types and handles empty input. The joint regression exercises values above the exact integer range of a double.

* [Join extraction](../../../../SummonDB/Portfolio/JoinFactors.lean) uses aliases as vertices and references in predicates as hyperedges. It enumerates all separating widths through eight relations and up to width two above that, plus individual vertices and equality edges. It requires a connected inner equijoin graph. Each reader can combine two independent single-table factors or consume one detached subgraph.
* [Measure extraction](../../../../SummonDB/Portfolio/MeasureFactors.lean) tries each fact family and each pair. It compares lifting filters into grouping keys with retaining common conjuncts, shares aggregate terms, and keeps the finest date grain required by a consumer. A fresh request must reconstruct the published program before using a filtered producer.
* [Online planning](../../../../SummonDB/Portfolio/Online.lean) prices residual work and schedules joint dependencies. The bounded solver uses row counts and distinct counts as estimates. These statistics never establish uniqueness. The planner retains direct routes. The algebra checks cover bag laws and filtered join updates, with executable differential tests for SQL generation.
* [Refresh](https://github.com/henneberger/summondb-lean/blob/f4811bd8c1f965870a6d2e0354ccb61836d596fb/tests/duckdb/portfolio.py) keeps immutable file contributions and filters withdrawn units from mixed segments. A changed version of a file replaces its contribution. Two independently updated sides join at read time, including new rows against new rows. A packed multi-table factor may require full invalidation when a dependency changes. The local Iceberg adapter conservatively invalidates visibility on delete-file changes. The cap counts live Parquet payloads including dead space until compaction. Staging, metadata and query scratch need separate capacity.

## Reproduction

From the repository root with the local fixtures and benchmark environment installed, run

```sh
lake build icebergPortfolio SummonPortfolio SummonDB.Portfolio.Algebra.Checks
py=.lake/build/portfolio-env/bin/python
root=.lake/build/duckdb-test/tpch-iceberg-v3
out=benchmark-results/portfolio/balanced/factorized
"$py" tests/duckdb/portfolio_prebuilt.py "$root" "$out/generic" --all --generic-only
"$py" tests/duckdb/portfolio_prebuilt.py "$root" "$out/shared" --all --shared-only
"$py" tests/duckdb/portfolio_prebuilt.py "$root" "$out/unrestricted" --all
"$py" tests/duckdb/portfolio_prebuilt.py .lake/build/duckdb-test/sf100 "$out"
```

The [early full-catalogue run](initial/sf1.md) predates the single-root dispatch fast path. The [SF100 diagnostic](sf100.md) used the five-template time-limited workload before the final generic partial-sum changes. It selected specialized summaries, had an empty Q11 result on all four bindings and did no remote data reads in the on arm. Its serving ratio cannot establish a general factorization speedup.
