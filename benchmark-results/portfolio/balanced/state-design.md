# What to materialize for the short SF100 workload

> Archived experiment. The commands and results apply to [the original revision](https://github.com/henneberger/summondb-lean/tree/f4811bd8c1f965870a6d2e0354ccb61836d596fb). The Python harness and workload-specific rewrites have since been removed.

The [paired trace](revised/sf100.md) has four repetitions per template. The planner needs two completed observations and checks every three completions. That leaves very little time to build. The best long-lived state can be a poor purchase for a short stream. Use the costs below as hypotheses for admission. The physical probes used local files, outside the HTTP cache and without contention. Only Q12 has been checked end to end against saved answers in this probe.

## Desired state before choosing any implementation

| Consumers | Reusable information | SF100 evidence | Short-run decision |
|---|---|---|---|
| Q2, Q11, Q16 | Supplier key, nation name, region key and a nullable complaint flag, ordered by key | 1.93 MiB, 40 ms local build | First shared candidate to price against the best existing rewrite. Measure remaining scans and joins. |
| Q12 | Counts for high and low priority by receipt day and ship mode for each intersecting lineitem and orders file pair | 2.06 MiB total, 3.30 s local build, 3.7–4.6 ms local reads | First high-value candidate for sustained use. Build incrementally if the source scan can be shared or enough future demand exists. |
| Q6 | Sum of discounted extended price grouped by exact day, discount and quantity | 11.77 MiB and 12.50 s build in the [earlier run](quick/sf100.json) | Defer a dedicated full build. Keep exact daily keys for arbitrary bounds. |
| Q2, Q16 | Part key, size, brand, type and manufacturer | 70.00 MiB and 0.93 s local build | Defer. A projected copy competes with cheap native column projection. Try dictionary-coded postings per size only if they cut the remaining join work. |
| Q11 | Optional per-nation grand total and maximum grouped part value | Gives an exact rejection test when the threshold is above the maximum | Defer. An empty-result optimization could distort this workload. Keep a grouped reader for nonempty cases. |

The first two candidates together require about 4.00 MiB of measured payload. A 128 MiB cap is an upper bound, not a target. Build time, admission delay and continued foreground work are more restrictive here.

### Shared supplier state

Keep one row per supplier–nation match using a left join. Q11 joins partsupp to this narrow state, applies the current nation, and uses the existing grouped subtotal reader. Q16 projects matching supplier keys for the original NOT IN, preserving null keys. Q2 can filter the narrow relation by region before the partition minimum. Defer wide supplier output attributes until after minimum filtering only when a unique supplier key is established for that snapshot. Otherwise keep the original Q2 rewrite. Preserve every minimum tie and sort by all original keys before LIMIT. A cheaper alternative is a raw supplier-key/nation-key/complaint projection with a tiny nation join at read time.

Demand should accrue at the common supplier input across templates. Q2 and Q11 both completed by request three. At the first scheduling opportunity, a shared supplier projection could have had two observations even though neither full statement had repeated. A complaint extension first seen in Q16 must be costed separately. Do not predict future columns from the benchmark sequence.

### Q12 file-pair rollup

The observed order-key file ranges match one-to-one, with no overlap between ranges. Each pair contains at most 3 million orders. The built state has 868,497 rows across all 50 pairs. Apply only the two row-local date comparisons during construction. Keep receipt day and ship mode, with counts for each priority class. Null priority contributes to neither class, and the group survives. The reader applies the current mode set and half-open date range, adds the counts and retains the original output types and ordering.

Q12 completed at requests 2, 9, 12 and 18. After the second observation, the last two calls consumed 4.11 s combined in the revised adaptive trace. A 3.30 s standalone build leaves at most 0.81 s of sequential savings before HTTP, validation and contention. If publication misses request 12, only 2.13 s of Q12 work remains. Prefer bounded partial publication over a global barrier. For every eligible pair, read either a complete partial or the direct restricted join. Union all disjoint contributions and regroup before serving the result. A sample of covered pairs is never an answer.

Derive overlap from trustworthy active-file bounds. Missing or uncertain bounds require conservative overlap. If one file intersects several others, include every intersecting pair once. The identity includes both table UUIDs, file and sequence identities, field mappings, expression version and applicable delete visibility for both sides. Add new pairs, withdraw removed ones, and reuse only unchanged pairs. The current diagnostic reads Parquet directly only after checking that the pinned fixtures are delete-free. Production readers need Iceberg visibility. The diagnostic is not a new planner or a timed benchmark arm.

### Q6 and Q11 limitations

All 50 lineitem files span the same minimum and maximum ship dates. A narrow date range alone cannot skip files using those bounds. The Q6 build needs approximately six to seven direct reads to recover its measured setup cost before overhead. The last two calls in the revised trace cost 4.30 s. If exploiting an already running scan, account for extra columns, unfiltered rows and grouping CPU. A summary populated only from filtered rows is not a complete file summary.

Q11's four tested fractions were 0.000091–0.000118. For Peru and Jordan, the largest part values were only about 0.0000032 and 0.0000029 of the respective totals. As a diagnostic, using 0.000001 returned 98,069 and 95,879 groups. Keep the recorded trace intact. Add a separately labeled distribution spanning both empty and nonempty results before using Q11 to judge admission. For a nonempty output the grand total and maximum cannot reconstruct the qualifying rows.

## Planner gaps, in implementation order

1. **Profile common subplans.** [Online.lean](../../../SummonDB/Portfolio/Online.lean) groups full normalized queries and filters singleton shapes before candidate construction. Factor common projections, joins, invariant filters and retained predicate keys first. Count each completed root once per subplan. Keep full semantic checks at dispatch.
2. **Compose substitutions with immediate rewrites.** Both the admission loop and lookup prioritize immediate rewrites over stored join supports. [JoinIndex.lean](https://github.com/henneberger/summondb-lean/blob/f4811bd8c1f965870a6d2e0354ccb61836d596fb/SummonDB/Portfolio/JoinIndex.lean) offers separate supplier indexes. Enumerate direct, factored, state-backed and factored-plus-state readers. Let them compete on measured residual cost. Keep stable producer identity independent of the current bindings.
3. **Plan the build topology.** [Iceberg.lean](../../../SummonDB/Portfolio/Iceberg.lean) currently reconciles fact files with whole dependency pins. Expose key bounds and per-file row counts. Generate bounded join pairs, price peak live memory rather than all dependency rows, and extend the existing transfer and publication checks to cover both sides. The current 48-byte estimate gives 7.2 GB for all orders versus 144 MB per pair, before other hash and execution overhead.
4. **Price time to first useful read.** The current horizon uses observed count as forecast. Learn interarrival gaps, completed build throughput, bytes actually read and foreground slowdown. Discount demand that arrives before publication. Log the competing plans and each rejection reason. Retain direct execution for cold traffic.
5. **Validate partial coverage.** Test missing bounds, overlapping ranges, duplicate keys, null priorities, unmatched rows, a changed file on either side, delete files and interrupted publication. Then rerun the same paired workload with no prebuilt state. Report construction and foreground costs separately and count only actual reads from state.

## Reproduce the local probe

Run after fixture generation and a completed quick check, passing the directory containing reference.jsonl and direct.json.

```sh
python tests/duckdb/portfolio_state_probe.py .lake/build/duckdb-test/sf100 .lake/build/duckdb-test/quick-sf100-v2
```
