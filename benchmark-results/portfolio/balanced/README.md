# SF100 balanced Iceberg workload

> Archived experiment. The commands and results apply to [the original revision](https://github.com/henneberger/summondb-lean/tree/f4811bd8c1f965870a6d2e0354ccb61836d596fb). The Python harness and workload-specific rewrites have since been removed.

## Quick check

Run `tests/duckdb/bench_sf100_quick.sh` from the repository root to use the existing fixture. It writes results to `.lake/build/duckdb-test/quick-sf100/report`.

[Revised run](revised/sf100.md) · [Raw trace](revised/sf100.json) · [Earlier run](quick/sf100.md)

The revised planner rewrites Q2 to a partition minimum when both region predicates agree, keeping tied winners. Q11 reuses a grouped decimal sum within one statement. Q6 previously paid 12.5 seconds for a large grouped build. For large snapshot-wide groupings the planner now charges at least one second per 50 million rows, a heuristic informed by that run. No state was admitted in the revised short run. The result measures direct SQL factorization and avoided construction overhead. It provides no evidence about steady-state reuse. The same seed, substitutions and settings were used in both runs. Timings are single local measurements.

The short run uses the entire SF100 fixture and four shuffled passes of Q2, Q6, Q11, Q12 and Q16. These templates cover correlated minimum cost, filtered revenue, inventory aggregation, a date-filtered join and distinct supplier counts. They were selected for the time limit after observing direct query costs. Q6 and Q12 visit each date stratum once. The worker checks after three completions when free. The full 22-template run was stopped at the requested time limit. No aggregate claim about all 22 templates can be drawn from this subset.

```sh
root=.lake/build/duckdb-test/sf100
out=.lake/build/duckdb-test/quick-sf100
python tests/duckdb/portfolio_balanced.py "$root" "$out" --quick --seed 20261222
python tests/duckdb/portfolio_balanced_report.py "$out" benchmark-results/portfolio/balanced/quick "$root" --quick
```

## Full workload design (optional long run)

One stream visits each of the 22 TPC-H templates exactly once per pass in seeded, shuffled order. There are 40 passes, 880 distinct SQL statements and no extra calendar workload. Every four passes, each template visits four strata in rotating order. Query templates without a designated numeric or date range use their own substitution domains. The workload is a custom experiment and does not implement the official TPC-H random streams.

| Query | Variation |
|---|---|
| Q4, Q5, Q6, Q10, Q12, Q14, Q15, Q20 | Ten windows each of 1–7, 28–92, 180–365 and 540–1,460 days with arbitrary day boundaries |
| Q1, Q3 | Cutoffs across four consecutive 570-day spans beginning 60 days into 1992 |
| Q7, Q8 | One, two, three and five full calendar years, varying starting year and dimensions |
| Q6 | Also varies discount width and quantity cutoff from 3 to 50 |
| Q18 | Thresholds in 220–249, 250–279, 280–300 and 301–325 with changing limits |
| Remaining templates | Distinct substitutions drawn from the extended catalogue domains |

Repeated individual literals are possible. The two arms use the same SQL sequence. Workload generation enforces uniqueness of complete vectors, treating symmetric Q7 pairs as equivalent. The driver saves the direct results and verifies column names, types, ordered rows and duplicates. Floating point comparisons use absolute and relative tolerances of 1e-12.

## Interpreting the measurements

The primary latency comparison gives each template equal weight via the geometric mean of its direct-to-adaptive total time ratio. Raw wall time captures the total experience including learning, spills, verification, reference handling and worker drain. Summed query times exclude between-request handling. Leave-one-out ratios expose sensitivity to single expensive templates. They use the recorded timings and do not replay admission with a template removed.

The test uses a single immutable, unpartitioned Iceberg v3 snapshot for each of eight tables. DuckDB dbgen produced 50 independent SF100 slices for the six scaled tables, with all columns retained. The two constant dimensions were written once. Shared manifests assign nonoverlapping row IDs and metadata validation checks all table counts. The 302 Parquet files occupy 32.26 GiB, including 600,037,902 line items and 150,000,000 orders. Low-cardinality column counts are measured before timing.

Both arms use the same DuckDB settings with four threads, 8 GB execution memory, up to 32 GB of temporary spill space and an independent 4 GiB cache_httpfs cache with 512 KiB blocks. Data travels over local HTTP. The direct arm runs first, and OS cache contents can persist. This tests pressure on the block cache without simulating remote storage latency. The adaptive arm has a fixed 128 MiB compressed published-state cap. Temporary staging files, execution memory and raw cache blocks are separate.

The Lean planner keeps 156 completed requests and considers building only after multiple observations. When the full table does not fit in cache, the planner requires evidence of cached fact data and charges a penalty based on input file coverage. A cached block does not imply complete column coverage. Online date rollups use day keys for arbitrary boundaries and year keys for guarded full-year predicates. The Q6 numeric cube uses a whole-snapshot witness to avoid repeating fine-grained cells in every file. The worker receives no future SQL or pass count.

## Reproduction

Use the existing DuckDB 2.0.1 portfolio environment with fastavro, tpch, iceberg and cache_httpfs installed. The following commands run from the repository root. Generation and publishing are needed only once per fixture.

```sh
lake build SummonPortfolio icebergPortfolio
root=.lake/build/duckdb-test/sf100
out=.lake/build/duckdb-test/balanced-sf100
python tests/duckdb/portfolio_sf100.py "$root"
python tests/duckdb/portfolio_sf100_publish.py "$root"
python tests/duckdb/portfolio_balanced_test.py .lake/build/duckdb-test/tpch-iceberg-v3
python tests/duckdb/portfolio_balanced.py "$root" "$out" --epochs 40
python tests/duckdb/portfolio_balanced_report.py "$out" benchmark-results/portfolio/balanced "$root"
```

## Quick run limitations

The first adaptive attempt exhausted the shared 8 GB execution pool while building the Q12 order join. The revised Lean admission rule estimates 48 bytes per dependency row and reserves half the execution pool for foreground work. It is a conservative heuristic, separate from the 128 MiB materialized state cap. The adaptive arm restarted from empty state with a fresh cache and the same saved direct references. The paired times exclude the failed attempt and one-time fixture generation. Q11 returned zero rows in all four cases, so this subset checks execution cost and empty-result correctness for Q11 only.

## Shared supplier projection

The [rewrite-only run](revised/sf100.md), [late admission experiment](shared-late/sf100.md) and [two-reader experiment](shared/sf100.md) used the same ordered bindings in both arms. Waiting for both templates to repeat delayed the build until request 15 and produced two reads (27.40 s adaptive versus 25.35 s direct). Counting one completed inventory query and one completed exclusion query as evidence for their shared supplier scan allowed the build after request 6. The 133.73 ms build used cached blocks and produced 1,689,883 bytes. Q11 read it twice and Q16 three times. A change to either pinned input invalidates the whole projection.

The final paired run took 24.28 s adaptive versus 25.52 s direct. Q2 alone saved 1.22 s with its existing rewrite. Q16's three state reads took about 2.60 s versus 2.59 s direct. The planner's initial estimate that file access accounts for a quarter of service time is a heuristic. These runs demonstrate earlier reuse and do not isolate an incremental runtime gain. Q11 returned no rows at SF100, so the online regression test also checks a populated inventory result.

See the [SQL-first design and planner gaps](sql-first.md) for executable materializations and local feasibility checks.

[Implemented Lean planner and validation](production/README.md) covers shared order units, ranked summaries, dictionary and prefix guards, and exact distinct groups.

## Factorized Iceberg planner

The [factorization report](factorized/README.md) compares unrestricted selection, generic factors and shared inputs on every TPC-H template. The default now admits the full catalogue. Use `--shared-only` to require two distinct selected consumers per producer and `--generic-only` to isolate the new join and measure rules.

## Earlier shared input experiment

The [common-input run](common-inputs/sf100.md) used the earlier narrow policy. Only the supplier lookup with two distinct consumers is eligible. Each row retains its source filename, supplier key, nation name and complaint flag. Both readers still join partsupp. Q2, Q6 and Q12 are unchanged controls. The [full-summary experiment](prebuilt/sf100.md) measures a different serving scenario.

In the paired run Q11 and Q16 together took 5.196 s off and 5.006 s on. Q2 varied by 260 ms without using state, more than the two consumers saved together. This sample cannot establish a reliable improvement. Q11 returned no rows. Setup was separate from serving and the SF100 snapshot stayed fixed.

The synthetic refresh regression in `tests/duckdb/portfolio_online_test.py` changes one supplier file version and its complaint value. Lean keeps 49 file identities, rebuilds one and produces the same rows as a complete refresh. Changing the nation pin invalidates the lookup. The current adapter stores immutable partials and compacts fragmented generations when needed.
