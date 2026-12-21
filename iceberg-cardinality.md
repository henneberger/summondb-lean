# Optional exact cardinalities for Iceberg on DuckDB

Design and gap assessment for this checkout (base `2679de5`, including local edits). Scope is the Lean library and the DuckDB harness under `tests/duckdb`. This is a source review. The TPC-H figures below are supplied examples, not measurements from this checkout.

**First deliverable — use an exact visible count for one bound scan even when every other scan has only estimates.** Feed it to costing immediately. For semantic rewrites, add a snapshot-scoped proof path and start with global `COUNT(*)`, empty scans and redundant limits. Keep today's plan available if the fact cannot be established or revalidated. No mandatory profiling query, full table profile or all-tables coverage.

The largest missing piece is the connection between external evidence and the scope of the optimizer's correctness theorem. Most of the proposed mathematical vocabulary and many of the target rewrites already exist.

## What reaches a plan today

| Path | What exists | Missing for this use |
|---|---|---|
| [DuckDB export](tests/duckdb/candidate.cpp) → [Lean import](tests/duckdb/Main.lean) | GET sends `EstimateCardinality(ctx)`, optional distinct counts, type sizes, numeric bounds and sometimes a sample. The importer treats NDV zero as absent, labels sample profiles sampled and scales filter hits for costing. | An independent optional visible-count field with source identity and validation. Neither a numeric zero nor an estimate that happens to be correct certifies emptiness. |
| [Iceberg catalog](SummonDB/Adapters/Iceberg/Catalog.lean) → [format statistics](SummonDB/Statistics/FormatStats.lean) | Fragment IDs, epochs, partition/layout data, widths, zones, hierarchical profiles and snapshot comparisons. Profile collection uses `allRows` and fragment rows. | A metadata-only adapter from the pinned DuckDB Iceberg scan. Do not construct an empty row list to stand in for unread files. |
| [Iceberg optimizer](SummonDB/Adapters/Iceberg/Optimizer.lean) and [rules](SummonDB/Adapters/Iceberg/Rules.lean) | The default is `Catalog.standard`. An explicit Iceberg registry adds distribution, version-aware sharing and visibility rules. | The DuckDB harness builds its own filtered standard registry, excludes storage rules and disables `factor.equijoin-count-rollup`. Demonstrate eligibility, selection, export and execution for each new path. Enabling a registry alone cannot supply facts. |
| [Provenance](SummonDB/Statistics/Profile.lean) and [uncertainty](SummonDB/Statistics/Uncertainty.lean) | `isExactFresh` rejects samples, feedback, synthetic and stale profiles. `worstCaseTableBounds` already maps absent or ineligible profiles to unknown. `CardInterval.toCardBound` has a containment condition. | Prove or explicitly assume that each accepted fact holds for the bound data. `rowBoundProperty_correct` requires every source count to be correct. Avoid that premise for mixed coverage. |
| [Bounds](SummonDB/Metadata/Cardinality/Bounds.lean), [constraints](SummonDB/Metadata/Constraints/Catalog.lean), [incremental analysis](SummonDB/Metadata/Cache/Constrained.lean) | `CardBound` supports unknown, one-sided bounds, exact, meet and exact extraction. `TableConstraints.holds` covers bounds, non-null columns, keys and FDs. `ConstrainedAnalysis` builds and refreshes facts. | Bind sparse base facts to source occurrences and supply checked intermediate evidence. Refresh or invalidate analysis when evidence changes even if graph shape stays fixed. |
| [Result and prepared plan](SummonDB/Optimizer/Result/Core.lean) | `OptimizationResult.sound` proves bag refinement for **every** database conforming to the source schemas. `statsAt_eq` proves agreement with the estimator. | A constant derived from one snapshot cannot satisfy that universal claim. Preserve the existing API and add a conditional result with execution guards. |

## Evidence contract

Use three independent kinds of evidence. **Base** counts describe rows visible to a specific scan. **Intermediate** counts describe complete outputs of bound expressions, including filters and joins. **Distribution** facts describe a particular expression, key tuple or group on that input. Availability of one says nothing about availability of the others.

| Available evidence | Allowed action |
|---|---|
| Missing, unsupported, timed out or stale | Leave the relevant bound unknown. Continue ordinary optimization, including any independent valid facts. |
| Sample, sketch, profile estimate or partial execution | Rank candidates only. A partial observation can supply a lower bound only with a separate proof of containment. |
| Validated lower or upper bound | Apply consequences of that inequality. An upper bound of 100 suffices to remove a zero-offset fetch of 100. |
| Exact visible count, including zero | Set both bounds, override the corresponding cost estimate and enable rules whose other premises hold. |
| Contradictory certified bounds | Reject the conflicting evidence and its dependents, log the conflict and replan. An inconsistent interval cannot certify an empty result. |

### Acquire and validate

1. Bind the table UUID, snapshot ID, schema and field IDs, partition spec, applicable deletes and scan scope. For multiple tables use the complete dependency vector. Include pushed filters, residuals, row policies, bound parameters, types, comparison semantics and relevant session settings. Distinguish counts before and after each filter. Match canonical expressions structurally after lookup, since DAG positions change during rewrites.
2. For a complete set of active, disjoint data-file occurrences with no applicable deletes, sum physical record counts for an unrestricted scan. With deletes, count distinct applicable deleted **positions** per file or use an independently validated live count. Resolve equality deletes, sequence applicability and overlaps before claiming exactness. Never subtract delete-file record totals. A remaining physical count can still provide an upper bound. See the [Iceberg specification](https://iceberg.apache.org/spec/).
3. For a filtered scan, add zero for proven exclusions, live counts for proven all-pass files and exact qualifying counts for resolved mixed files. An unresolved file with at most 40 live rows plus 60 known matches gives **[60, 100]**. Use that bound for LIMIT, keep COUNT executing. Conservative bounds may prove exclusions without witnessing actual extrema.
4. Accept a learned count only from a complete, successful observation of that logical output. Reject early termination under LIMIT/EXISTS, sampled batches, incomplete partitions and double-counted retries. Record a separate validated fact alongside ordinary feedback. Skip acquisition when it would require an uneconomic extra scan.
5. Retain immutable file summaries across snapshots only where content, decoding and field semantics still match. Recompute visibility and coverage for each snapshot. Revalidate dependencies at prepared-plan execution and execute against the same pinned bindings. If unavailable, discard the specialized plan and use the ordinary bound query. Never silently substitute the latest snapshot for requested time travel.

### Carry evidence through Lean

Start with a conditional preprocessing pass. Map verified scan counts into sparse `TableBounds.ofList` and use `TableConstraints` for derived base properties. Represent intermediate facts by a bound subplan and a predicate that its evaluated output satisfies the claimed bound. Transport them across rewrites only with the required equivalence proof. Keep cost estimates separate.

Prove the pass preserves schema and refines the original under `db.Conforms sources ∧ cs.holds db ∧ intermediateFactsHold db`. Run the standard optimizer on the specialized DAG, restrict its existing theorem to this hypothesis and compose refinements. Keep the original alternative for comparison. The existing cost guarantee is relative to the input passed to optimization. It does not cover evidence collection or guarantee speedup against the original query.

The adapter must justify the database hypothesis. Document any trusted external assertion and its validation checks. An epoch, an exactness flag or a matching hash alone supplies no Lean proof. Carry dependencies through export and prepared-plan reuse. For order-sensitive consumers require ordered equivalence or an appropriate refinement. Guard against suppressing errors, volatile calls and side effects.

## Missing deductions and where to attach them

### Counts plus containment

Add a reusable lemma over the existing list-backed tables. If each row occurs in A at most as often as in B and lengths agree, the bags agree. A strict deficit anywhere would make the total smaller. For filters prove the stronger list identity by sublist and length. Equal counts alone cannot distinguish two different one-row tables.

* Apply to a filter and its input, an added conjunct and the weaker filter, semi/anti joins and their left input, or DISTINCT and its input. For `INTERSECT ALL` equal to the left size infer left containment in the right. For `EXCEPT ALL` equal to the left size infer disjointness. Respect output coercions and duplicate semantics.
* Extend [forward transfer](SummonDB/Metadata/Cardinality/Transfer.lean) with selected reverse inequalities and a bounded worklist. A filter output lower bound of 100 pushes its input lower bound to 100. An input upper bound of 100 then proves identity. Stop safely on budget exhaustion. Clamp estimates to sound bounds without promoting a clamped estimate to evidence.
* Reuse [materialization rules](SummonDB/Rules/Materialization) and [snapshot compensation](SummonDB/Optimizer/VersionedIncremental.lean). For cached US orders and a US/USD query, containment plus equal counts permits reuse. For fragments prove their bag sum is contained in the query, then compare totals. Individual containment and a matching sum can still double-count overlaps and miss rows.

### Match counts and key discovery

[Join statistics](SummonDB/Statistics/RelationshipsExt.lean) already include FK coverage, unmatched rows, fanout and overlap. [Join elimination](SummonDB/Rules/Join/UniqueElim.lean) already has `UniqueKeyMatch`, `ExactOneMatch`, `project_leftJoin_elim` and `project_innerJoin_elim_fk`. Derive their premises for the **same** inputs and full ON predicate, including residuals.

For each left occurrence let m be its match count. Write N for left size, S for semi, I for inner and O for left outer. Then S counts positive m, I sums m and O sums max(1,m).

| Test | Consequence |
|---|---|
| S = N or S = 0 | All or no left occurrences match, respectively. Simplify semi and anti joins. |
| I = S or O = N | No left occurrence matches twice. A left-only projection can drop the outer join. |
| S = N and I = S | Exactly one match each. A left-only projection can drop the inner join. |

I = N alone admits match counts [0, 2]. These are local facts about participating rows. They do not establish global right-key uniqueness. For Q10 reuse [winner selection](SummonDB/Rules/Aggregate/TopKey.lean) and [sum rollup](SummonDB/Factorization/SumRollupRule.lean). Moving dimension lookups after Top-N still requires proof that grouping, revenue, ordering, ties and payload reconstruction survive the move.

For exact key frequencies under ordinary equality, sum `fL(k) × fR(k)` over non-null keys for I and sum `fL(k)` where `fR(k) > 0` for S. Derive O = N + I − S. Reuse [joinSummary_pairs](SummonDB/Statistics/Relationships.lean). Add a checked route from persisted complete maps to these counts and join COUNT answers. Exclude null-bearing equikeys, handle null-safe equality separately and reject unmodelled residuals.

For a scalar x, `COUNT(DISTINCT x) = N` proves non-null uniqueness. For grouping use D(X), the count of distinct projected tuples **including** null groups. D(A,B) = D(A) means each A group has one B class. Reuse [composite distributions](SummonDB/Statistics/Extended.lean) and [domain correlation](SummonDB/Statistics/DomainCorrelation.lean). The profile's non-null composite NDV cannot substitute for D. Rows (1,NULL) and (1,7) expose the error. Require comparison semantics compatible with Lean row equality before generating a `FunctionalDep`. Scope expression dependencies such as `lower(email)` to their bound projection and preserve the requested output when dropping grouping keys.

### Aggregates, constants and order

* [Metadata elimination](SummonDB/Optimizer/MetadataElim.lean) already proves summary aggregation, hybrid scans, constant/domain synthesis, existence and disjointness results. Bind those summaries to visible data. Global COUNT returns one typed row even for empty input. COUNT(x) needs non-null counts, COUNT(DISTINCT x) needs non-null NDV, and zero nulls can simplify IS NOT NULL. An uncorrelated EXISTS needs only a positive lower bound or zero upper bound. Correlated cases require evidence per binding. A total group count cannot decide HAVING COUNT(*) > k for each group.
* [Unique-key aggregation elimination](SummonDB/Rules/Aggregate/KeyElim.lean) already lowers supported singleton calls including COUNT(*), literal COUNT and numeric SUM/AVG/MIN/MAX. For an ordinary nonempty key list before HAVING, G = N proves singleton groups. Exclude global aggregation, grouping sets and post-filtered counts. Add general nullable COUNT(x) via a null test and validate DuckDB result types, decimal widening, overflow and floating semantics before extending calls. In Q13 the outer join can fan out and unmatched customers contribute zero to COUNT(orderkey). Check each grouping separately.
* [Limit composition](SummonDB/Rules/Sort/Limit.lean) and [ordered partitions](SummonDB/Optimizer/SubdivisionAggOrder.lean) provide starting points. With upper bound U, offset ≥ U gives empty, zero offset and fetch ≥ U removes only the fetch, and U ≤ 1 can remove a safe sort. For ordered OFFSET skip complete leading files only with verified cross-file order, full tie/null semantics and exact qualifying prefix counts. Preserve ordering within the boundary file and adjust the residual offset. A sort-order ID alone is insufficient.

## Persistent statistics backlog

Numbers refer to the proposed 136-item inventory. Each row identifies existing work and the additional capability worth building. The presence of a Lean model does not establish a persistent collector or DuckDB implementation.

| Proposed family | Reuse | Remaining work in priority order within the family |
|---|---|---|
| Iceberg 1–19 | [Format profiles](SummonDB/Statistics/FormatStats.lean), [subdivisions](SummonDB/Adapters/Iceberg/Subdivision.lean), visibility and version rules | Read pinned manifest coverage and delete applicability first. Preserve optional field metrics, transform/spec changes, bounds versus extrema, null/NaN coverage, split offsets and sort guarantees independently. |
| Parquet 20–32 | [Pruning](SummonDB/Storage/Pruning), [Bloom](SummonDB/Storage/Summaries/Bloom.lean), [dictionary encoding](SummonDB/Storage/Encoding/Dictionary.lean) | Cache footers and optional page indexes by file identity. Use Bloom negatives for exclusions under compatible encoding. Cache safe dictionary transforms per column chunk and scan fallback pages separately. [Parquet encodings](https://parquet.apache.org/docs/file-format/data-pages/encodings/) allow fallback. |
| Distributions 33–47 and correlations 48–60 | [Frequency](SummonDB/Statistics/Frequency), [histograms](SummonDB/Statistics/Histogram), [extended statistics](SummonDB/Statistics/Extended.lean) | Persist complete small-domain frequencies with null buckets, joint grouped tuples and conditional facts. Add frequencies across disjoint row sets, union distinct sets, never sum NDVs without disjoint value domains. Per-file FDs can conflict across files. Keep sketches and correlation strengths for costing. |
| Joins 61–75 | [Relationships](SummonDB/Statistics/RelationshipsExt.lean), [match bounds](SummonDB/Metadata/Properties/MatchBounds.lean) | Prioritize exact hot-key maps with explicit coverage, then composite and filtered match certificates. Heavy hitters alone omit the tail. Persist lookup payloads only when reuse warrants the space. |
| Layout 76–90 | [Physical statistics](SummonDB/Statistics/PhysicalStats.lean), [perfect hash](SummonDB/Physical/Aggregate/PerfectHash.lean), [streaming](SummonDB/Physical/Aggregate/Streaming.lean) | Connect verified order, live positions, range and width to executable choices. For integral keys, N = non-null NDV = hi − lo + 1 within a certified interval proves density. Direct lookup still needs probe bounds checks. Removing the array requires stable physical key order and positional access. |
| Predicates 91–105 | [Expression distributions](SummonDB/Statistics/Relationships.lean), [bitmaps](SummonDB/Storage/Summaries/Bitmap.lean) | Persist truth masks keyed by expression and file positions, intersect with current visibility. Q13 can cache rows excluded by WHERE, including UNKNOWN. Reuse under NOT requires separate truth states. Two substring hits still need the ordered LIKE test. |
| Aggregate states 106–118 | [Segment summaries](SummonDB/Storage/Summaries/MetadataAgg.lean), hybrid aggregation and [factorization](SummonDB/Factorization) | Answer grouped COUNT from complete visible frequencies. For Q1 merge per-key states on all-pass files, skip excluded files and scan the rest exactly once. Track non-null presence, arithmetic types and merge legality. Q2 minima need all tied payloads. |
| Workload 119–136 | [Feedback store](SummonDB/Statistics/Calibration.lean), [cost accounting](SummonDB/Cost/Accounting.lean), [objective](SummonDB/Optimizer/Objective.lean) | Persist reuse, collection time, bytes, requests, memory, churn and realized savings. Admit when expected reuses × savings per use exceeds collection, storage and maintenance costs. Bound space and evict obsolete entries. |

### Physical decisions to benchmark after the evidence path works

* For Q11, G nonempty groups among N rows imply maximum size ≤ N − G + 1 and at least max(0, 2G − N) singletons. Each extra row can turn at most one singleton into a larger group. At 31,680 rows and 29,818 groups that gives 27,956 singletons and maximum size 1,863. Benchmark allocating larger state on the second occurrence. The counts do not identify which groups repeat.
* Compare direct joins, one-sided and two-sided preaggregation using actual intermediate counts where available. Include grouping and materialization costs. High fanout motivates exploration. Distributivity, null handling, multiplicity and numeric behavior must independently justify [product factorization](SummonDB/Rules/Aggregate/FactorProduct.lean).
* Benchmark small Q2 membership sets, hash build orientation, full sort versus bounded Top-N and preallocation against ordinary DuckDB execution. Exact rows do not choose a universal threshold. For 37,967 groups at load 0.7, 54,239 slots × 32 bytes ≈ 1.66 MiB before rounding. A spill guarantee also needs capacity growth, variable payloads, thread-local copies, concurrent buffers and an enforceable reservation. Keep a safe fallback.

## Delivery and acceptance

1. **Sparse scan evidence.** Extend the DuckDB protocol with optional source-scoped bounds and a reason for rejection. Test two scans with only one exact, exact zero versus absent, filter pushdown, no deletes, overlapping deletes, equality deletes and snapshot changes. With evidence disabled, preserve the existing path.
2. **Guarded rewrites.** Add conditional refinement and prepared-plan checks. Demonstrate a scan-free typed COUNT and redundant fetch removal. Change the snapshot, policy or parameter after preparation and verify revalidation or replanning. Check the emitted physical tree and actual bytes read.
3. **Intermediate proofs.** Add filter containment, join multiplicity and grouped NDV deductions. Test duplicate bags, [0,2] matches, null keys, conflicting file-local FDs, incomplete observations and empty scalar aggregates. Remove one necessary premise at a time and verify the dependent rewrite disappears unless independently justified.
4. **Persistent reuse and specialization.** Compare cold and warm Q1/Q2/Q10/Q11/Q13 runs against DuckDB on the same snapshots. Compare typed bags, ordered results where defined, ties and errors. Report planning plus collection time, wall time, bytes, peak memory, spill, hit rate and rejection reasons. Retain only measured wins.

Extend [Iceberg statistics tests](SummonDB/Tests/Statistics/Iceberg.lean), [metadata acceptance](SummonDB/Tests/Metadata/Acceptance.lean) and the [DuckDB harness](tests/duckdb/run.sh). Include a real pinned Iceberg fixture alongside the row-backed Lean examples. A theorem test, a selected-plan test and a differential execution test answer different questions.
