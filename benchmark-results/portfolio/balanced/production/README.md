# Iceberg portfolio planner

> Archived experiment. The commands and results apply to [the original revision](https://github.com/henneberger/summondb-lean/tree/f4811bd8c1f965870a6d2e0354ccb61836d596fb). The Python harness and workload-specific rewrites have since been removed.

The [workload designs](../sql-first.md) are now candidates in the varying-binding and online modes of `icebergPortfolio`. Candidate selection, query eligibility, residual SQL, join ownership, build batching and costing live in Lean. The DuckDB adapter reads Iceberg metrics, executes the selected SQL, checks guards under a generation lease and submits measured bytes to the existing publication validator. The supported input is the DuckDB 2.0.1 TPC-H catalogue and the existing temporal fragment.

## What the planner can choose

| Consumers | Lean source | Retained state and coverage |
|---|---|---|
| Q16 | [FinalGroups](https://github.com/henneberger/summondb-lean/blob/f4811bd8c1f965870a6d2e0354ccb61836d596fb/SummonDB/Portfolio/FinalGroups.lean) | Exact count of distinct suppliers after complaint exclusion. Only predicates on grouping keys move to the reader. Any input snapshot change rebuilds the entire projection. |
| Q4, Q12, Q21 | [OrderUnits](https://github.com/henneberger/summondb-lean/blob/f4811bd8c1f965870a6d2e0354ccb61836d596fb/SummonDB/Portfolio/OrderUnits.lean) | Separate order priority, shipping and late-supplier aggregates. Offer individual, paired and three-output builds. A shared build materializes input CTEs once per unit. The reader joins late supplier keys to current dimension tables. |
| Q5, Q7, Q8 | [Geography](https://github.com/henneberger/summondb-lean/blob/f4811bd8c1f965870a6d2e0354ccb61836d596fb/SummonDB/Portfolio/Geography.lean) | Share order, customer, supplier and line revenue. Preserve separate date and geography grains, and join extra dimensions only in branches that need them. |
| Q2, Q3, Q18 | [PartitionRanks](https://github.com/henneberger/summondb-lean/blob/f4811bd8c1f965870a6d2e0354ccb61836d596fb/SummonDB/Portfolio/PartitionRanks.lean) | Snapshot-wide ranked partitions with boundary ties. Q2 covers five disjoint suffixes and limits through 100. Q3 covers cutoff dates in 1992–1998 and limits through 10. Q18 covers nonnegative integer thresholds and limits through 150. |
| Q9, Q11 | [Guarded](https://github.com/henneberger/summondb-lean/blob/f4811bd8c1f965870a6d2e0354ccb61836d596fb/SummonDB/Portfolio/Guarded.lean) | Q9 indexes up to 128 dictionary terms, deduplicating each term within a part occurrence. Q11 keeps the top 256 inventory values plus one omitted-value witness per nation after global grouping. Failed coverage runs the original query. |
| Q6 and calendar | [Rollup](https://github.com/henneberger/summondb-lean/blob/f4811bd8c1f965870a6d2e0354ccb61836d596fb/SummonDB/Portfolio/Rollup.lean), [Temporal](../../../../SummonDB/Portfolio/Temporal.lean) | Sort the whole-snapshot numeric cube for exact day, discount and quantity predicates. Offer bounded pairwise temporal combinations alongside the full family and singletons. |

[Iceberg](../../../../SummonDB/Portfolio/Iceberg.lean) associates each order file with every lineitem file whose order-key range may intersect it. Missing or invalid bounds never prune files. Disjoint sorted ranges use binary search. An order row therefore sees all of its lines before either existence test. The unit witness includes both input identities and visibility versions, field mappings, extra dimension pins and the build program. A change to a matching line file rebuilds its owning units. Iceberg scans apply deletes. Publication remains atomic after all units finish. Conservative whole-snapshot invalidation remains intentional for finalized DISTINCT, inventory prefixes and ranked partitions.

[Online](../../../../SummonDB/Portfolio/Online.lean) estimates scratch separately from the 128 MiB retained-state cap. It rejects oversized units and scales batch width from one to four using the estimated peak. A new finalized answer can displace a measured lookup even if the latter left most of the original work in the reader. The relative construction costs remain heuristics. Full-table candidates can still be rejected at SF100 due to scratch or too few completed requests.

## Verification

* [Final build checks](checks.txt) include all 22 roots on eight snapshot stages, with cold and replay checks, deletion vectors, withdrawal, recovery from corrupt state, missing bounds and zero capacity. The focused topology test supplies a high demand count to exercise expensive admissions. It checks **27 fresh queries** on the small fixture, with 23 covered reads and four intentional or data-dependent fallbacks. For Q11 the test verifies descending values and compares rows within equal-value groups. The paired benchmark verifier is unchanged.
* [SF100 Q12 stream](q12-stream.txt) used 12 different bindings, one foreground cursor, a concurrent worker and a 4 GiB HTTP cache. A preliminary serial implementation failed to publish in time for any hit. With bounded batching the build started after four completions, took 14.70 s under load and published 3,007,740 bytes after ten completions. Request 11 was already underway. Request 12 read the summary in 109 ms. All answers matched independent executions. The targeted diagnostic recorded a single hit. The diagnostic preceded the final range-index optimization.
* [Paired quick run](sf100.md) covers five templates at SF100. It has only four requests per template. All five materialized reads in the quick run used the existing supplier lookup. The new summaries stayed below the demand needed to justify their build costs. The test excludes fixture construction. Its Q11 answers are empty.

## Reproduce

From the repository root with the portfolio Python environment and existing local fixtures, run:

```sh
lake build icebergPortfolio SummonPortfolio
lake env lean SummonDB/Tests/PartitionRanks.lean
root=.lake/build/duckdb-test
for t in online order_units temporal_pairs final_groups guarded balanced planner; do
  python "tests/duckdb/portfolio_${t}_test.py" "$root/tpch-iceberg-v3"
done
python tests/duckdb/portfolio_test.py "$root/tpch-iceberg-v3"
python tests/duckdb/portfolio_unit_stream_test.py "$root/sf100"
tests/duckdb/bench_sf100_quick.sh "$root/sf100" "$root/quick-sf100-production"
```
