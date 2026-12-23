# From the workload to materializations to Lean rules

> Archived experiment. The commands and results apply to [the original revision](https://github.com/henneberger/summondb-lean/tree/f4811bd8c1f965870a6d2e0354ccb61836d596fb). The Python harness and workload-specific rewrites have since been removed.

Start with the smallest relation that still answers a family of queries with new literals. Share the expensive scans when building related summaries. A common join input is rarely the best published result. The [last paired run](shared/sf100.md) still spent 16.68 of its 24.09 foreground seconds on Q6 and Q12, and the three Q16 supplier hits saved no measurable time.

## Five materializations checked on SF100

Each SQL link contains a build and parameterized reader. Q2 and Q11 also have a merge stage. All 20 saved results matched by column names, types, cardinality and ordered values using the benchmark verifier. [Raw measurements](mv-probes.txt) are separate local DuckDB probes, with four threads, 8 GB and Zstd Parquet. Build includes writing the output. Read includes fetching results. These probes bypass the HTTP cache and background worker. No observations of future requests go to the planner.

| SQL | What remains after building | Rows | Bytes | Build s | Read ms | Optimistic future reads to repay |
|---|---|---:|---:|---:|---:|---:|
| [Q12](../../../tests/duckdb/mv_design/q12.sql) | Receipt day × mode, two priority counts per join unit | 868,497 | 1,248,657 | 3.60 | 1.0–1.7 | 2 |
| [Q6](../../../tests/duckdb/mv_design/q6.sql) | Ship day × exact discount × exact quantity, sum of revenue | 1,389,271 | 6,833,981 | 9.03 | 2.3–4.7 | 5 |
| [Q16](../../../tests/duckdb/mv_design/q16.sql) | Brand × type × size, final distinct supplier count | 187,500 | 198,930 | 5.91 | 11.7–12.4 | 7 |
| [Q11](../../../tests/duckdb/mv_design/q11.sql) | Nation subtotal and ranked inventory prefix per disjoint part range | 321,250 | 2,974,553 | 8.50 | 7.2–7.6 | 19 |
| [Q2](../../../tests/duckdb/mv_design/q2.sql) | Best 100 qualifying rows with ties per region × size × material | 125,000 | 1,939,343 | 17.97 | 2.6–3.0 | 38 |

The five outputs total **12.58 MiB**. Temporary working space, publication metadata, old generations and any persisted partials are extra. The last column divides local build time by the previous adaptive mean per template less local read time, rounded up. It mixes two environments and is useful only for prioritizing experiments. Measure actual cache misses, contention and publication lag before admission. All five standalone builds would cost about 45 seconds locally. In four passes with a two-observation gate, even Q12 is marginal. Publish Q12 first for sustained demand, then compare Q6 and Q16 based on observed frequency. Keep the immediate Q2 and Q11 rewrites for short streams.

### Which transformations justify these tables?

* **Q16** moves every changing predicate outside the aggregate because each is constant within a group. Keep the complaint exclusion inside with the original NOT IN semantics. Every reader filters and sorts final counts. Adding per-file distinct counts is wrong when the same supplier appears in two files. Start with snapshot-wide state. For incremental maintenance, partition by a stable hash of supplier key so each distinct member belongs to one shard. Recompute complete affected shards and add counts across disjoint shards. Preserve zero-count groups and invalidate globally on a change to the exclusion set's null membership.
* **Q12** removes mode and receipt bounds but retains both date comparisons. High and low are separate predicates, since null priority contributes to neither. Sum per-pair counts after applying the reader filters. The probe packs all units in one file. Production needs unit identity alongside each partial or in a manifest. The alternative of merging equal days and modes further reduces serving rows while losing independent removal unless partials remain available.
* **Q6** retains three independent axes. No assumption of month boundaries or fixed discount width. An empty selection must produce SQL NULL. The existing global rollup is already the right logical shape. A dense copy per file can exceed the cap. One option is a small number of disjoint file batches with exact daily summaries per batch, sized from pilot compression. Rebuild only touched batches. Reuse an in-flight scan only when it includes every contributing row and required column.
* **Q2** computes minimum cost per part and region before ranking, preserving all minimum ties. Rank separately for each combination of lifted predicates. Local top 100 with boundary ties suffices for a global top 100 over complete disjoint part ranges. A row with 100 strictly better local peers cannot enter the global answer. The probe proves unique supplier keys before late payload lookup and validates suffix membership against the snapshot for all five material tokens. Require unique part keys or prove compatible part filtering. For unsupported suffix patterns use the existing window rewrite. Keeping only merged winners requires rebuilding on removals unless the contributing runs are retained.
* **Q11** first completes each part within its range. Keep the first 256 values plus rank 257 and the complete subtotal per nation and range. Compute the global cutoff from subtotals, counting each exactly once. If any omitted value can exceed it, use the ordinary query. All four trace answers were empty. A separate Peru fraction of 0.0000025 matched 16 rows and 0.000001 correctly failed the coverage check. The prefix length is an experimental sizing choice. It does not define the accepted SQL domain.

## Broader workload

The [40-pass trace](../online/continuous/sf10.md) identifies Q9 as the largest remaining cost at 31.30 foreground seconds. Q3 spent 11.43 seconds. Three more executable designs passed four fresh bindings each on the smaller local fixture. These are feasibility checks, with no SF100 cost claim.

| SQL | State and reader | Evidence |
|---|---|---|
| [Q9](../../../tests/duckdb/mv_design/q9.sql) | Build a token dictionary from part names. Map each token to all dictionary needles it contains, deduplicate (part,needle), then aggregate profit by needle, nation and order year. Only serve validated literal substring searches in the dictionary. | 88,662 bytes. Check join expansion before scaling. |
| [Q3](../../../tests/duckdb/mv_design/q3.sql) | Suffix revenue per order is constant between consecutive ship dates. The strict lower bound starts at order date plus one day. Split each interval into disjoint aligned power-of-two blocks. Keep top ten with ties per block and segment. Merge only blocks containing the cutoff. | 2.23 MiB. Local build fell from 13.09 s for day expansion to 2.73 s for blocks. Checked nonnegative date offsets and spans under 256 days. |
| [Q18](../../../tests/duckdb/mv_design/q18.sql) | Complete quantity sums per order, rank by price and date within each exact total, and retain 150 with ties. Filter by any threshold and merge for limits up to 150. Verify key uniqueness and customer membership before late lookup. | 607,144 bytes. Covers the wider 220–325 threshold workload, including below the current 300 floor. |

The other fourteen shapes suggest the following targets. These are design proposals, not new measurements.

| Consumers | Proposed grain, measures and restrictions |
|---|---|
| Q1 and both calendar readers | Ship day, return flag, line status. Store quantity, price, discount, discounted price and charge sums, separate non-null counts and row count. Apply exact bounds before month or year regrouping. |
| Q4, Q12, Q21 | Share a bounded orders–lineitem scan. Q4 counts orders by order day and priority after any late line. Q21 needs finalized orders with multiple suppliers, exactly one distinct late supplier and the number of its late lines. Roll up by nation and supplier name. Q12 counts lines under its own stricter filter. |
| Q5, Q7, Q8 | Share customer and supplier geography enrichment. Emit separate revenue summaries for same-nation order day by region and nation, directional nation pairs by ship year, and order year by customer region, part type and supplier nation. Use yearly state only for whole-year predicates. Preserve both numerator and denominator for Q8. |
| Q10, Q15 | Returned revenue per customer and order day, and shipped revenue per supplier and ship day. Re-sum before ranking. Never merge local winners alone. High cardinality warrants a cost gate. For hot month buckets, scan uncovered boundary days and include all maxima ties. |
| Q13 | Base count of non-null order keys per customer and sparse ordered word-pair exclusion counts. Correct the distribution for affected customers, including zero-order customers and null comments. |
| Q14, Q17, Q19 | Share part enrichment. Emit daily promo and total revenue, brand/container extended price after complete part-average qualification, and shipping-filtered revenue by disjoint container class, brand and quantity. Q19 must count each matching line once. |
| Q20 | Restrict by nation and name prefix first. For hot portions retain shipped quantity by part, supplier and day. Avoid a global high-cardinality cube. Apply availability comparison after range summation and deduplicate supplier membership. |
| Q22 | Per phone prefix store positive balance sum/count for all customers and an ordered balance histogram with counts and sums for customers without orders. Compute one average over the selected prefixes before probing the histogram. |

## Projecting down into the Lean planner

1. **Classify predicates by their referenced columns and evaluation stage.** In Online.summarize retain observed literal variation by AST position, alongside shape frequency. A constant observed so far can stay in a producer only when the reader rechecks it. Lift grouping-key predicates directly, add missing filter dimensions for additive measures and require a coverage proof for dictionary mappings, bounds or rank limits. Use shape only for demand.
2. **Separate reading final groups from merging partial groups.** Fold.aggregates and calls reject DISTINCT and Fold.lower expects decomposable measures. Add a separate final-group candidate for Q16, with no aggregate rewrite at read time. Prove residual predicates depend only on output keys. Start with Candidate.whole and existing snapshot validation. Keep the rejection in the additive path. Rollup.liftedColumn currently uses a short list of column names. Replace that decision with column dependencies, including negated LIKE, inequality and IN.
3. **Make join units explicit for Q12.** Online.targetFor currently pins one fact inventory and folds every dependency snapshot into the program. Iceberg.refreshSql filters one filename. Extend the unit key to cover both active input identities, mappings, sequences, expression version and applicable delete visibility. Enumerate every potentially overlapping pair using conservative bounds. Missing bounds imply possible overlap. A partial answer unions valid pairs with direct execution of all missing pairs before grouping. For Q2/Q11/Q18 require connected ranges covering complete grouping keys before local ranking. A join pair alone does not prove that property.
4. **Cost the actual physical operator.** Online.learn rejects a full orders dependency at 48 bytes × 150 million rows. Cost one three-million-row build side per verified Q12 unit, include aggregation memory and bound concurrency. Charge all units for total IO and CPU. Measure the first useful unit through cache_httpfs. Pause under foreground pressure and preserve completed work. Price Q16's distinct hash table separately from its tiny publication. Compare against the best current reader, including immediate rewrites.
5. **Generalize Rank.lean and checked dispatch.** Replace fixed quantity bands with partitions derived from complete group values or intervals. Use strict-rank pruning only within fully covered partitions. Add a data-dependent guard to the checked reader for Q11. Evaluate guard and read under the same generation lease. Keep direct fallback for incomplete coverage, unverified dictionaries, stale pins or unsupported ordering.
6. **Share work across roots after deriving the output grains.** Represent one scan with multiple independently priced outputs. Reuse the existing portfolio search for shared producer cost and separate retained bytes. One admitted root must never force unrelated outputs to be built. Track build time, hits, foreground savings against the best alternative, and invalidation rate per output. All transformation and eligibility decisions belong in Lean.

## Reproduction

Use the portfolio Python environment and a completed quick run with saved references. Each probe creates temporary files and removes them on exit. The range checks are specific to the pinned, unpartitioned, delete-free local fixture. Production execution must preserve Iceberg visibility.

```sh
python tests/duckdb/portfolio_mv_design.py .lake/build/duckdb-test/sf100 .lake/build/duckdb-test/quick-sf100-early 12 6 16 11 2
python tests/duckdb/portfolio_mv_extra.py .lake/build/duckdb-test/tpch-iceberg-v3 9 18 3
```
