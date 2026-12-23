# Continuous Iceberg workload

> Archived experiment. The commands and results apply to [the original revision](https://github.com/henneberger/summondb-lean/tree/f4811bd8c1f965870a6d2e0354ccb61836d596fb). The Python harness and workload-specific rewrites have since been removed.

[Measured results and per-query breakdown](sf10.md) · [Full trace](sf10.json)

The live driver runs until its input closes. Each line contains a JSON object with an optional id and a sql string. Send trusted read-only DuckDB TPC-H catalogue statements or supported temporal SELECTs. This local harness is unsuited to untrusted SQL. The worker retains a rolling profile and a bounded job log. The database, cache and materializations survive between requests in the same process. The current adapter binds a fixed Iceberg snapshot for the session.

```sh
lake build SummonPortfolio icebergPortfolio
python tests/duckdb/portfolio_online_test.py
python tests/duckdb/portfolio_online.py "$SF10_FIXTURE" --live < queries.jsonl
```

## Reproduce the finite measurement

```sh
python tests/duckdb/portfolio_online.py "$SF10_FIXTURE" --epochs 40 --output sf10.json
python tests/duckdb/portfolio_online_chart.py sf10.json
python tests/duckdb/portfolio_continuous_report.py sf10.json
```

This local benchmark uses the original-layout Iceberg v3 SF10 fixture with HTTP range reads. Each arm starts with its own empty 4 GiB cache_httpfs cache. The adaptive worker shares the foreground cache. A 128 MiB cap covers published compressed Parquet, excluding staging, reader leases and the raw HTTP cache. No state is prebuilt. Both arms use four DuckDB threads. Binding and fixture setup are outside the timer. Direct runs first, so OS cache effects may persist. Both arms execute identical SQL and fetch the full result. The adaptive arm checks ordered results, types, names and multiplicity with a 1e-12 float tolerance.

A pass is a reporting window of 26 requests. The driver shuffles the 22 TPC-H templates and interleaves four calendar queries. It never resets the planner or waits at a pass boundary. The 40-pass run checks that all 1,040 SQL strings are distinct. The finite generator supports up to 50 passes and widens the substitution domains for long runs. For example Q5 uses rolling years, Q11 varies its fraction, Q13 varies ordered word pairs and Q18 and Q21 vary their limits. This is a custom mixed workload. The TPC-H subtotal shares resources with the calendar queries. Different parameter distributions and ordering preclude a controlled comparison with the six-pass run.

## Scheduler

The [Lean scheduler](../../../../SummonDB/Portfolio/Online.lean) considers the latest 156 completed requests. It requires a repeat observation and an uncontended direct baseline. Normally it checks for new work every six completions. A settled portfolio with no pending builds backs off to 24 completions. Under moderate pressure, a build must clear a higher expected savings threshold. Above four times the normal latency, the worker defers new work for the cycle. With at least three candidates waiting and no pressure, it can admit two builds together. It re-solves with the selected builds and existing producers before publication. The worker remembers compressed sizes across admissions, including failed fits. No pass index or remaining workload length goes to Lean.

## SQL changes

* **Rolling dates.** Keep aligned order-date buckets at month grain for rolling years. A January binding cannot cause a change to yearly grain and a subsequent rebuild for February.
* **Q13 and Q22.** [Comment summaries](https://github.com/henneberger/summondb-lean/blob/f4811bd8c1f965870a6d2e0354ccb61836d596fb/SummonDB/Portfolio/JoinIndex.lean) collapse rows by customer when fewer than two distinct supported words appear. The remaining rows retain exact text and counts. The reader applies LIKE in the requested order. A null comment never contributes to the count, but the key survives for existence checks. The eight-word dictionary supports 56 ordered pairs. A repeated word or an unknown word falls back to direct execution.
* **Q15.** [Supplier totals](https://github.com/henneberger/summondb-lean/blob/f4811bd8c1f965870a6d2e0354ccb61836d596fb/SummonDB/Portfolio/CustomerRevenue.lean) sum discounted revenue by supplier and month. The reader merges months before finding the maximum and joining supplier details. Monthly leaders alone would lose suppliers who win across the combined period. This candidate uses a whole lineitem snapshot witness and requires aligned boundaries. It competes with Q10 for space.

## What the run showed

Cumulative foreground savings turned positive at pass seven. The final ten passes took 20.91 s against 65.72 s direct, with 200 of 260 requests served from state. The Q10 monthly summary took 33.65 MiB and served 35 requests. The Q13 comment summary took 58.88 MiB and served 34 Q13 and 34 Q22 requests. The Q15 candidate stayed out of the portfolio. At 100,000 suppliers its estimate of 84 months at 12 bytes per entry is about 96 MiB. This exceeds the remaining space. The supplier lookup for Q11 was built three times. Q11 still lost 0.35 s across the full run.

The direct arm ran while some Lean compilation and targeted test work was underway. The planner and execution adapter were loaded before the adaptive arm started, with the same SQL stream and verification code. Treat the timing ratio as a single local observation. It cannot isolate the effect of the scheduler from the longer horizon, additional rewrites and changes in substitution domains.

## Remaining SQL opportunities

[Diagnostic SQL](patterns.sql) on the same fixed Iceberg snapshot exposed two promising patterns.

1. Q9 consumed 7.28 s of the last 20.91 s. The two million part names contain just 92 distinct space-separated words. None contains another word from this vocabulary as a substring. All 40 Q9 needles occurred in the vocabulary. For this snapshot, profit could be summed by distinct word per part row, supplier nation and order year. Expanding each part row only once per distinct word preserves LIKE multiplicity. Match dictionary entries against the predicate at read time. Require a snapshot-bound coverage check and direct fallback for arbitrary substrings, wildcards, or changed vocabulary. At four lineitem files, 25 nations and seven years, the estimated output is at most 64,400 groups on this fixture. The main risk is multiplying the build join work. Q20 can use the same tokenization but must check the beginning of the name.
2. Of 15 million order comments, 3,800,624 contain at least two supported words. The current summary retains their text. A 56-bit mask can encode the eight times seven ordered pairs instead. For each pair, test whether the first occurrence of the first word ends before the last occurrence of the second begins, allowing adjacent words. Group by customer and mask and retain a separate valid-order count. Preserve all-null customer groups for Q22. This would trade build CPU for space and avoid per-hit string comparisons. Neither proposed rewrite was used in the measured run.
