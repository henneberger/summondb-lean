# One Iceberg state budget for the TPC-H workload

**Decision.** Keep SummonDB's typed multiroot DAG for finding consumers and optimizing the remaining computation. Reuse the state portfolio solver and DuckDB worker design from ~/orchiddb/cypher-lean. Let all 22 roots compete for one budget, including a direct route for each. Only admitted producers live between snapshots. Existing DBSP operators remain useful for small, bounded branches and as a reference for signed correctness.

## Baselines and constraints

* [SummonDB SF10 probe](benchmark-results/iceberg-streaming-sf10.md), checkout 1875881. With column statistics, 238 live nodes include 48 full inner hash refreshes and 25 keyed aggregates. Zero aggregates cross root boundaries. The probe did not offer persistent producers. Its DBSP execution tests were small.
* I reran the existing cypher-lean binaries at SF1 with a 16 MiB session budget. All 22 answers matched across the four passes. [Timings](benchmark-results/iceberg-streaming-sf10/cypher-lean-sf1.txt) were 2,895 ms direct, 2,900 and 2,907 ms observing, 2,795 ms planning and waiting, then 617 ms ready. [18 programs](benchmark-results/iceberg-streaming-sf10/cypher-lean-sf1.csv) retained 6,967,240 bytes. The 18 replays do not imply 18 distinct queries or any cross-query synthesis. One pass per stage gives a functional control. It cannot establish SF10 performance, maintenance cost or comparative speedup between repositories.
* The older checkout at 42a2cfa has multiple generations of this work. Start with bench/JOINT.md and bench/WORKLOAD.md. The early four-query experiments and the PostgreSQL DBSP results answer different questions. Both checkouts use Lean 4.19. The native worker depends on its extension's binding and allocator infrastructure.

Reproduce the control from ~/orchiddb/cypher-lean with the built extension and harness.

```sh
out=$(mktemp -d)
JOINT=1 WORKLOAD_PROFILE="$out/control.csv" STATE_BYTES=16777216 sh summon/run.sh 1 1
```

## Implementation order

### 1. Establish one workload and two independent controls

Promote [the probe](tests/duckdb/StreamProbe.inc) into a test target with a shared wire decoder. Export stable table UUIDs, field IDs, snapshot bindings, bound parameters, root ordinals and consumer sites from the DuckDB binder. Remove the fixture-only table inference by row count and type shape. Pin one vector before binding all 22 queries. Use [IcebergCatalog.toOptimizer](SummonDB/Adapters/Iceberg/Optimizer.lean), real statistics and explicit update weights. Run evidence specialization and predicate normalization before consolidation. Preserve a mapping from each original consumer to its normalized producer.

Keep DuckDB's physical operator trees independent. Share immutable state handles, never mutable operators. Execute each residual through the existing single-root lowerer until multiroot export is needed. Compact live nodes and remap decisions before execution. Keep an ordinary pinned plan for every root.

**Exit test.** On the same SF1 and SF10 fixtures compare direct DuckDB, current SummonDB and the old worker with reuse disabled and enabled. Compare schemas, duplicate multiplicities and required ordering with explicit tie handling. Record version, pins and layout. Include two same-size, same-schema tables as an identity collision test.

### 2. Bring over the portfolio solver before expanding the rewrite catalog

Isolate CypherLean/Factorization/{Cost,Search,State}.lean plus Materialize/{StateBudget,StateCapacity}.lean as a small pinned dependency or namespaced port with provenance. Check reuse permissions before moving source. Keep cypher-lean as a separately runnable oracle. Avoid a dependency on its whole SQL compiler. First exchange serialized candidate fixtures between binaries to avoid conflicting Lean or DuckDB runtime registrations.

Map StatePortfolio.Problem to a **consumer per bound aggregate site**, with an ordered mapping back to roots. A Path stores one producer's retained bytes, build, maintenance and per-consumer read costs. JointRead covers residuals requiring several producers. Use direct evaluation for unsupported consumers. Use [multiroot accounting](SummonDB/Cost/Accounting/MultiRoot.lean) to charge shared production once and residual work per consumer. Avoid double-counting nested sites by pricing complete compatible routes per root. Reprice after selecting shared scans. Preserve feasible results and a reported optimality gap when search fuel runs out.

Use summon/joint.hpp's Covers, OfferCombinations, OfferRanges and Choose as behavioral references. Match typed inputs, filters, keys and measures structurally. Generate wider measure vectors and finer date grains even when no individual root requested them together. Preserve exact-match restrictions for distinct support. Generate candidates from all roots on the first planning pass. Use observations for costing and future demand, without requiring two warmups to discover the known workload.

**Exit test.** Replay identical portfolio inputs at zero, 16 and 128 MiB. Check feasibility and total charge against the old solver, allowing equal-cost routes. Force two consumers to share a synthesized SUM/COUNT/MAX vector, reject mismatched filters and verify changed date bounds. Require an explain record for every admission, rejection and fallback.

### 3. Implement one complete path for Q1 and Q6

Use [AggState](SummonDB/Rules/Aggregate/Partial.lean) and [partialAggStatesDecompose_sound](SummonDB/Optimizer/SubdivisionAggOrder.lean) for global states. Extend the proof pointwise to overlapping group keys, filtered measures, empty groups and non-null denominators. Check DuckDB decimal scale, accumulator width and overflow separately from rational arithmetic. The current [file sum operator](tests/duckdb/file_sum.hpp) assumes independent complete groups. Add a cross-file merge for partial groups.

Start with the existing worker as an execution oracle. Expose a small interface for pinned inventory, build, merge, publish, read and release. Adapt summon/background.hpp, working.hpp and ranges.hpp behind it. Q1 and Q6 can share projected input work when cheaper, with separate filters and states. Offer fixed, daily and direct choices. Compare table, file and validated row-group grains. Pack small contributions into blocks. The control spent 65,536 bytes for one Q6 scalar and 458,752 bytes for four Q1 groups. Allocating a collection per tiny file summary would erase the expected savings.

**Exit test.** All 22 roots still execute. Q1 and Q6 match fresh execution for fixed and shifted dates, overlapping files, empty input, NULLs and partial cache hits. Unsupported cases take the direct route. Measure actual state and scratch bytes alongside source bytes read.

### 4. Make reuse safe across Iceberg generations

Implement this contract before enabling cross-snapshot hits in step 3. Start with immutable pins only. Extend [conditional dispatch](SummonDB/Optimizer/Result/Conditional.lean) with complete dependency coverage. [SnapshotBinding](SummonDB/Optimizer/Evidence.lean) checks delete counts and currently omits formatVersion from matchesLive. Add that check and keep a separate per-file visibility witness. Neither fragment position nor aggregate delete counts identify unchanged rows.

* Bind producer semantics, policy scope, UUID, immutable file occurrence, range, data sequence, schema/default mapping, partition spec and tuple, and effective delete identities including vector offsets. Resolve applicability through the reader. Include every joined dependency. Reuse the older driver's conservative invalidation first. Rebuild a whole affected file on delete changes and all affected joined state on dimension changes.
* Reconcile active units with [versioned subdivision reuse](SummonDB/Optimizer/VersionedIncremental.lean). Every target occurrence has one origin, reused or rebuilt. Record completed empty units. Withdraw departed units, remerge replacements and rebuild on uncertain overlap. Treat equality traces from summon/equality.hpp as optional budgeted indexes. Require fresh visibility evidence after compaction, rollback or history loss.
* Stage a complete generation, verify coverage, then conditionally switch the head. Keep prior generations leased until readers drain. Use the old publication and recovery tests and [delivery deduplication](SummonDB/Stream/Updates/Delivery.lean) as models. The session cache needs an explicit durable manifest and recovery path for restart reuse. Persist packed summaries, without duplicating the Iceberg base tables.
* Distinguish three signals. Caught up requires verified published coverage at the observed head and no unresolved work. An unchanged vector can bypass DBSP.step. Background capacity depends on measured foreground pressure and cancellable reservations. Cold eviction can reuse the older idle-query epoch and reader-reference checks. Poll or reconcile after missed notifications. A failed catalog read leaves freshness unknown.

**Exit test.** Adapt summon/check-{churn,deletes,equality-trace,groups,rollup,background}.sh. Add real v3 deletion vectors, same-count different deletes, append, overwrite, compaction, dimension-only change, rollback, interrupted publication, replay and an old reader. Compare every root after every transition. Require zero fact reads for a fully covered unchanged generation and zero rereads of unaffected files for a file-backed append. Report fallback scans separately.

### 5. Price incremental joins and extend coverage by marginal savings

Separate bootstrap hash choice from maintenance policy in [Objective](SummonDB/Optimizer/Objective.lean) and [DBSP.Plan](SummonDB/Stream/DBSP/Plan.lean). Offer full refresh, indexed signed probes, one-sided lookup and affected-file rebuild. Use observed changed sides, key fanout, bucket bytes, probe locality, shared arrangements and dependency churn. Include the simultaneous-change cross term. Check [physical eligibility](SummonDB/Physical/Availability.lean) separately. Sorted streaming aggregation and durable incremental state are separate choices.

| Next consumers | Infrastructure and decision |
|---|---|
| Q5, Q7–Q9, Q11, Q20 | Reuse summon/lookups.hpp and join_fold.hpp for pinned nation/region domains and eligible fact preaggregation. Preserve duplicate multiplication. |
| Q14, Q15 | Track part dependency for promo revenue. Share supplier totals before MAX and tie lookup. Recompute cheap final stages. |
| Q18 | Port threshold membership first. The SF1 control retained 57 keys. A key set alone cannot repair a threshold crossing. Price a complete rebuild against contributions for provably affected orders. |
| Q4, Q12, Q21 | Share compatible delivery comparisons. Distinguish qualifying line multiplicity, order existence and different-supplier conditions. |
| Q13, Q22 | Try [left-join histogram](SummonDB/Factorization/LeftJoinHistogram.lean) under verified constraints and first/last-match counts for anti membership. |
| Q2, Q3, Q10, Q16, Q17, Q19 | Benchmark selective extrema, revenue groups, exact distinct support and keyed probes. Keep direct execution when retained maps or rebuilds exceed their benefit. |

**Exit test.** Compare independent admission, joint admission and no reuse on identical pins. Sweep stable repeats, changed predicates, append-heavy and delete-heavy traces. Report cold cost, warm latency, refresh lag, planning and build time, break-even reads, spill, retained and peak bytes, and actual sharing across roots. Count tracked allocator usage separately from DuckDB memory, templates, in-flight builds and pinned old generations. Enforce a total memory limit and a separate durable byte limit. Reject or spill before exceeding either. Scale beyond SF10 only after these limits and recovery tests pass.

The success criterion is lower total workload cost at bounded state and exact results. There is no target number of materialized queries or hash refreshes.
