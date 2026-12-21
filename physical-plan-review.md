# SummonDB physical plan review

Scope is the supplied single-threaded SF1 native and Iceberg v3 captures. All proposals reuse existing scans, filters, projections, joins, aggregates, CTEs, unions and ordering operators. Some require new optimizer equivalences or evidence checks. No new executor is assumed.

## Regenerated capture, December 20 at 21:21–21:22

Native SF1 recorded 21 queries at 2,139.2 ms against 791.6 ms. Q1 has a physical tree and no timed CSV row. The harness prints the cause to stderr. The report labels any missing query FAIL/TIMEOUT, so the cause remains open. Excluding Q1 from the earlier gaps gives +241.57 ms on the same 21 queries, compared with +1,347.6 ms now.

| Query | Earlier gap ms | New gap ms | What the new plan does |
|---|---:|---:|---|
| Native Q9 | +7.21 | +738.71 | Crosses filtered part with supplier (200M estimated pairs), then builds on 6M lineitems. Join filtered part to lineitem first, retain both keys for partsupp. |
| Native Q8 | +1.45 | +229.06 | Crosses part with supplier (14.18M estimated pairs). Restore the selective part to lineitem join before supplier. |
| Native Q2 | +21.57 | +89.70 | Crosses part with supplier (4.44M estimated pairs). Connect through partsupp and restrict suppliers to Europe early. |
| Native Q7 | −0.32 | +57.92 | Both country filters join late. Attach filtered nations to supplier and customer before joining the facts. |
| Native Q21 | +11.18 | +57.96 | Saudi Arabia joins after orders. Restrict supplier first. |
| Native Q12 | +97.92 | +31.47 | Lineitem predicates and inferred date bounds moved down. Orders still builds on the right. |
| Iceberg Q2 | +224.26 | +80.58 | The 4M estimated part × supplier product remains. |
| Iceberg Q10 | +341.93 | +7.60 | Now close to parity. |
| Iceberg Q14 | +162.75 | −7.79 | Now ahead. |
| Iceberg Q11 | +53.94 | −3.86 | Now ahead. |

Q9, Q8 and Q2 explain 78.5% of the new native gap. Their part × supplier products follow the original input order. Check which connected alternatives reach final selection before tuning byte weights. EquiDP already minimizes cross count before cost inside its search. The selected trees alone cannot show whether a connected candidate was generated, discarded or later rewritten.

Iceberg ran all eight queries in 719.1 ms against 651.1 ms, down from 1,419.83 ms against 638.64 ms. The other seven together lead by about 12.5 ms excluding Q2. All ten acceptance cases recorded wins.

## Earlier capture and original recommendations

Gaps below are SummonDB minus DuckDB in milliseconds. Positive means slower. Summing the displayed rows gives 1,124.88 vs 838.20 native and 1,419.83 vs 638.64 Iceberg. The suites overlap and have different query coverage. Keep them separate.

| First experiments | Observed gap | Share of suite net gap | What to change first |
|---|---:|---:|---|
| Native Q12 | +97.92 | 34.2% | Move all lineitem conditions below the join and reverse the build |
| Native Q1 | +45.11 | 15.7% | Share arithmetic and aggregate states. Some of the gap may persist |
| Native Q13, Q2, Q20 | +70.54 | 24.6% | Group or restrict before joining, share the reduced input |
| Iceberg Q10, Q2, Q14 | +728.94 | 93.3% | Prune scan columns in all three, change join order in Q10 and Q2 |
| Iceberg Q11 | +53.94 | 6.9% | Build German supplier keys first, keep the shared totals |

These numbers are the gaps under investigation, not savings forecasts. Even matching DuckDB on the five largest native losses leaves about 73 ms to recover. The path to a lead is eliminating passes DuckDB still makes, especially in Q2, Q10, Q11, Q13, Q17 and Q20.

### Evidence and limits

I matched the 22 native and eight Iceberg SummonDB trees to the local `.lake/build/duckdb-test/{direct,iceberg}-q*.tree` dumps and inspected the corresponding `.selected` and `.stats` files. Native DuckDB has measured operator rows. SummonDB and both Iceberg trees show estimates. All actual intermediate counts below come from native DuckDB. Scan output rows can reflect runtime filtering and do not measure physical rows read. Operator timings from the analyzed plans come from a different measurement than the summary. Do not subtract them from summary times.

The Iceberg harness times DuckDB's prepared Execute and SummonDB's inner execute call at different boundaries (tests/duckdb/iceberg_v3.hpp and tests/duckdb/candidate.cpp). Acceptance timings use a single timed pair. Identical constant-result plans with large reported ratios are weak evidence of planner wins. Small differences throughout need paired repeats. No alternative plans were timed for this review.

## Iceberg first — follow the columns

The missing Projections field alone is inconclusive. In the saved scan records a zero column-list length keeps the original bound columns in Lower::scan. The stats give their widths. This explains why a native plan can look similar and behave differently. For example, native Q14 already binds 4 and 2 columns. The Iceberg view binds 16 and 9. The following are requested logical widths, not measured bytes decoded.

| Query | Current scan requests | Target, including predicate inputs |
|---|---|---|
| Q10 | customer 8, orders 9, lineitem 16, nation 2 | 7, 3, 4, 2. Orders needs order key, customer key and date. Lineitem needs order key, return flag, price and discount |
| Q2 | part 9, supplier 7, partsupp 5, nation 4, region 3 | 4, 7, 3, 3, 2. Drop size, type and region name immediately after filtering. Keep supplier details only for output |
| Q14 | lineitem 16, part 9 | 4 and 2. Ship date, part key, price, discount and the part key/type pair |
| Q11 | partsupp 5, supplier 7, nation 4 | 4, 2, 2. Supplier and nation contribute only keys after testing the name |
| Q15 | lineitem 4, supplier 7 | 4 and 4. Keep supplier key, name, address and phone |
| Q1, Q6, Q13 | 7, 4, 3 respectively | Already narrow. Q13 can drop order key if counting rows is equivalent |
| Sparse join, nation LIMIT | orders 9, nation 4 | One key each |

**Implementation direction.** In SummonDB/Physical/Access/ScanColumns.lean, planScanColumns looks for single-use scans with particular nearby consumers. Propagate required column sets from every root through joins, filters, groups, ordering and shared references. At a join split demand by child, add condition columns, then discard keys with no further use. Semi and anti joins need only predicate inputs on the non-returned side. Union the demands of shared consumers, or compare independent narrow scans against sharing. Remap references once layouts are fixed, including dynamic filters. Keep columns needed internally for Iceberg deletes. Cost the resulting widths before choosing join order. A projection above a wide scan saves downstream space but cannot undo decoding.

### All eight Iceberg queries

| Query | Gap ms | Diagnosis and proposed plan |
|---|---:|---|
| Q10 | +341.93 | The right hash input is estimated at 2M returned lines, against 57K dated orders on the other branch already joined to customers. Build on narrow dated orders, probe with returned lines, sum by customer key, then attach customer and nation. Test ranking before fetching strings under the conditions below. |
| Q2 | +224.26 | Filtered part × supplier creates an estimated 4M pairs before partsupp connects them. Both branches apply Europe late. Use partsupp as the bridge and share the eligible rows as in native Q2. This can also remove DuckDB Iceberg's second partsupp branch. |
| Q14 | +162.75 | Same join orientation and date range as DuckDB. Isolate scan pruning first. Then benchmark building on the filtered month as native SummonDB does. Project promo status or evaluate it only on matches, depending on selectivity. Never filter away non-promo revenue. |
| Q11 | +53.94 | SummonDB already shares grouped totals but joins 800K partsupp rows to supplier before Germany. Apply Germany first, prune, retain grouped reuse. DuckDB Iceberg repeats the join, so there is room to lead. |
| Q1 | +24.55 | Both use ordinary hash grouping. DuckDB computes discounted price once and reuses quantity and price sums. SummonDB repeats the expression and has three AVG calls alongside sums. Apply the Q1 changes below. |
| Q6 | −2.74 | Same selective scan and scalar sum. Preserve the four-column request. No compelling reorder. |
| Q13 | −23.15 | Keep the customer-free histogram with a derived zero bucket when certified. Push the comment test into the scan if supported and retain the exact pattern. |
| Q15 | −0.35 | Keep shared supplier totals and reduce to all maximum ties before supplier lookup. Narrow supplier. Treat as parity. |

### All ten acceptance cases

* **3, sparse join (+24.263 ms).** Both already build on five range values. SummonDB's #9 for the range output exposes nine orders columns. Request only order key. Infer 0 ≤ order key < 5 from range(5) through the lossless equality cast and push it into orders. Retain the join and final sort. File skipping depends on layout. The accurate five-row estimate by itself saves no scan work.
* **1, 2a, 5a, 5b.** Both use constant data scans for counts. Keep exact snapshot-specific counts and invalidate on snapshot changes. There is no visible tree advantage to explain the timing ratios.
* **2b, 4a, 6b.** Keep EMPTY_RESULT for proven empty input or OFFSET beyond a sound upper bound. Deletes may lower that bound's realized count. They cannot justify an exact count from the pre-delete total.
* **4b.** Keep the ordered result, remove the redundant limit when at most 25 rows can survive, read only the key. Little absolute upside.
* **6a.** Keep delete-aware counting unless an exact live count is certified. Minimize user columns while preserving delete evaluation. DuckDB shows a constant scan. The measured SummonDB win does not establish that scanning is cheaper.

## Native TPC-H, in descending order of loss

### Q12 (+97.92 ms) — fix predicate placement before estimating the join

Every residual after order-key equality references lineitem alone. Split the conjunction even inside the join condition. Normalize the negated date comparison. Push receipt date in [1994-01-01, 1995-01-01) and MAIL/SHIP membership down. From ship < commit < receipt derive both earlier dates < 1995-01-01. Keep the two exact column comparisons below the join. Keep an exact membership check if scan filtering is optional.

Project just order key and ship mode, build on these rows, and probe with orders key and priority. Keep duplicate lines. DuckDB emits 885,773 scan rows and 30,988 filtered lines before the join. SummonDB builds on 1.5M orders and leaves the line tests inside the join. A second experiment projects priority to a high/low flag when cheaper than carrying the string. Preserve NULL behavior of both CASE expressions.

### Q1 (+45.11 ms) — shrink the per-row work

Compute discounted price once in a lower projection and reuse it for charge and the discounted sum. Remove redundant input slots. Share SUM(quantity) and SUM(price) with their averages. With proven non-null inputs, share one COUNT(*) across all three denominators. Otherwise retain the necessary per-column counts. Preserve decimal scale, AVG conversion, empty-input behavior and overflow semantics. Compare a separate AVG(discount) against a factored sum and shared count.

DuckDB uses PERFECT_HASH_GROUP_BY and specialized sums on native data. The current candidate grouped lowering uses PhysicalHashAggregate. A four-group sort is immaterial. If existing expressions can encode the two flags cheaply and reversibly, try a compact group key. Rearrangement alone may leave a real gap over 5.92M input rows. Do not assume a different aggregate implementation is available.

### Q13 (+27.49 ms) — count before the outer join

Apply the negative ordered LIKE pattern to orders, group by customer key and count non-null order keys. Left join counts to customers and coalesce missing counts to zero before the histogram. DuckDB reduces 1,483,918 qualifying orders to 99,995 groups. SummonDB joins the detail first. Keep the comment test on the orders side to preserve unmatched customers.

Better when proven safe, reuse the Iceberg strategy. With exact customer count, unique customer keys, valid non-null references and positive counts for matched groups, histogram the groups and append the missing-customer count only if positive. Otherwise use the left join. The DuckDB comment scan alone took 119.70 ms in the analyzed run. Substantial string work remains either way.

### Q2 (+21.57 ms) — share the eligible supplier offers

Filter part by size and BRASS suffix. Independently build Europe → nation → supplier. Join both through partsupp, beginning with the selective part keys. Materialize the qualifying relation once, calculate minimum cost by part from it, join back on part and cost, then Top 100. DuckDB has 747 parts, 642 offers and 460 groups. SummonDB shares only region and computes minima across European offers for irrelevant parts. Filtering on part is safe because eligibility is constant within a part. Keep all tied minima and ordinary cost equality. At 642 rows sharing the output attributes may be cheaper than looking them up again.

### Q20 (+21.48 ms) — restrict the grouping domain

Build forest parts using a prefix predicate, then candidate partsupp pairs. Intersect with Canadian supplier keys before touching lineitem. Share the small candidate set. Semi-join 1994 lines on **both** part and supplier before summing quantity by pair. Compare with availability and semi-join back to suppliers so each qualifying supplier appears once. DuckDB reduces 909,455 dated lines to 9,741 before aggregation even without early Canada. SummonDB groups the whole year. Never multiply quantities by duplicate candidate rows.

### Q5 (+17.56 ms) — move Asia to the customer side

Use Asia → five nations → customers → dated orders. Build on the resulting order keys and nation keys, then probe lineitem. Join supplier on supplier key and the same nation key. DuckDB has 30,183 customers and 46,008 orders before lineitem. SummonDB joins region last. Carry a numeric nation key and recover the label late when its mapping is unique. Preserve grouping by name if different keys can share a label.

### Q22 (+17.04 ms) — qualify customers before anti-joining

Compute the phone prefix once, filter to the seven codes, and compute the average over positive balances in that population. Apply the threshold to the outer population before building the right anti join against orders. DuckDB reaches 19,000 candidates from 150,000 customers. SummonDB tests absence first. Compare a narrow shared customer CTE against two scans with independent pushdown. Keep the direct anti join. Customers with orders still contribute to the average.

### Q21 (+11.18 ms) — test the more selective exclusion first

Start with late lines from Saudi suppliers. Test absence of another late supplier before existence of any different supplier. DuckDB reduces 156,739 candidates to 13,859 then 8,357 before final order status. SummonDB applies status and existence first. Compare status before and after exclusion, keeping only order and supplier keys for the two tests. Preserve candidate line multiplicity. A second line from the same supplier is not another supplier.

### Q18 (+7.87 ms) — reuse the quantity already computed

Aggregate lineitem once by order, filter SUM(quantity) > 300, and carry that same sum into orders and then customer. DuckDB gets 57 groups from 1.5M. SummonDB joins orders to customer early, scans lineitem again and repeats the sum. With unique order and customer matches, remove the second grouping. Otherwise preserve multiplicities with a final aggregate over partial totals if valid. DuckDB spends 90.67 ms on the unavoidable first grouping in its analyzed run.

### Q19 (+7.31 ms) — push the common restrictions of the OR

SummonDB already has side filters. Move ship instruction, AIR/AIR REG and the combined quantity range 1–30 to lineitem access. Push brand set, container set and size 1–15 to part. Keep exact local branch tests and the correlated residual. DuckDB reaches 323 lines and 485 parts before joining. An alternative projects a brand-derived branch identifier on part and tests the corresponding quantity interval. Overlapping intervals make naive splitting or a single line-side label unsafe.

### Q9 (+7.21 ms) — enrich the small side

Recognize literal contains for %green%. Join green parts to partsupp, attach supplier and nation key there, then probe with lineitem on the composite key and fetch order year. DuckDB enriches 42,656 pairs before 319,404 matches. SummonDB does supplier and nation work after expansion. Compare carrying a compact nation key against attaching the name early. Delay profit arithmetic until all filters pass.

### Q10 (+5.94 ms) — group on the customer key

Keep the native dated-orders build. Sum returned-line revenue by customer key immediately after the join, before carrying names, addresses, phones and comments. DuckDB collapses 114,705 lines to 37,967 customers. If customer and nation lookups are total and unique and ordering depends only on revenue, select the top 20 keys first, then fetch details and restore order. Respect the original tie semantics. Without those guarantees join dimensions before ranking and regroup if required.

### Smaller gaps and current wins

| Query | Gap ms | What to preserve or test |
|---|---:|---|
| Q8 | +1.45 | Preserve selective part → lineitem → dated orders. Replace the 25 × 25 nation product with America → customer nation on the customer side. Attach supplier nation independently after customer eligibility. Keep non-Brazil volume in the denominator. |
| Q11 | +1.19 | Share German partsupp values rather than only suppliers. Better, reuse the Iceberg grouped totals for both comparison and global sum where exact decimal types and overflow permit. Otherwise share the filtered product rows. |
| Q16 | +0.89 | Push size membership, brand exclusion and negative prefix into part. Replace the null-aware blockwise anti condition with hash anti only if both supplier keys are non-null. Test distinct group-plus-supplier followed by counting non-null suppliers. DuckDB removes only 24 duplicates, so a second grouping may lose. |
| Q6 | +0.13 | Same scan filters, product and scalar sum. DuckDB shows a specialized sum. No meaningful reorder. |
| Q15 | +0.09 | Shared totals, maximum, equality and supplier lookup are already well arranged. Keep all ties. No LIMIT 1. |
| Q4 | −0.17 | Keep the small dated orders build and right semi join. Retain the line date comparison before probing. Verify runtime order-key filtering reaches the scan. |
| Q3 | −0.32 | Keep segment → dated orders → shipped lines. If order key determines date and priority, test narrower grouping only if retrieving attributes costs less. Already just 30,519 matching lines in DuckDB. |
| Q7 | −0.32 | Both nation aliases are restricted. Compare supplier-first against the current customer-first plan using actual build bytes. Preserve the opposite-country condition. Avoid a forced swap for a tiny difference. |
| Q14 | −1.18 | Preserve the filtered-month build as a candidate. Compute revenue once for both sums and test a promo flag in place of carrying type strings. |
| Q17 | −2.76 | Try sharing the filtered part–lineitem rows for both AVG and detail. With unique part keys, all lines for the selected parts are present. DuckDB sees 6,088 lines for 204 parts. This could remove a full second scan and grouping of unrelated parts. Preserve the AVG threshold and every qualifying detail row. Benchmark against the winning current plan. |

## Optimizer changes and verification order

1. **Propagate column demand and split predicates before costing.** Include join residuals and expressions hidden behind projections, casts or boolean wrappers. Only move deterministic, safe expressions across valid join boundaries. Prefer normalized predicates the scan already accepts. Keep unsupported filters directly above the scan. Start with ScanColumns.lean and ScanFilter.lean under SummonDB/Physical/Access.
2. **Cost intermediate work, not just result size.** Price bytes requested, build rows × retained width, probe rows, keys, groups, repeated scans and materialization. Prefer connected joins when a bridge is available. Keep cheap small products as alternatives. Reconsider hash orientation after each reduction. Check the existing dynamic filter targets in SummonDB/Physical/Join/DynamicFilter.lean after remapping.
3. **Generate alternatives that remove work.** Move grouping below many-to-one joins, semi-join selective candidate keys into correlated aggregates, and share the smallest relation sufficient for all consumers. Compare writing and rereading that relation with recomputation. Keep proofs for uniqueness, totality, NULLs, ties and numeric behavior separate from cost estimates.
4. **Measure one change at a time.** For Iceberg Q14 and sparse join change only scan columns first. For Q10 and Q2 compare pruning alone, reorder alone, both, then aggregation or sharing. For Q12 compare predicate movement alone, then build reversal. Record requested columns, decoded bytes where available, rows entering hash builds and groups, peak memory, and paired warm execution medians with spread. Use identical timer boundaries. Measure planning separately.
5. **Check result equivalence before promotion.** Include empty inputs, duplicate offers and lines, ties, missing dimensions, NULL supplier keys, zero-order customers, snapshot changes and deletes. Verify output order where required. Use the same single-thread SF1 workload for comparability, then vary scale and selectivity before hardening any preference.
