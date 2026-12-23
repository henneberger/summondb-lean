# Historical fixed-binding TPC-H run on Iceberg v3

> Archived experiment. The commands and results apply to [the original revision](https://github.com/henneberger/summondb-lean/tree/f4811bd8c1f965870a6d2e0354ccb61836d596fb). The Python harness and workload-specific rewrites have since been removed.

**The [current benchmark](varying/README.md) varies all 22 query bindings on every pass and uses a 128 MiB cap.** The numbers below describe the earlier fixed-binding experiment. The driver and chart scripts now target the varying workload.

On the original SF10 layout, **four complete passes took 10.59 s with joint admission and 25.78 s direct**. This includes preparing and building state once. The first pass cost 6.85 s including setup versus 6.53 s direct. A workload that runs only once has little reason to pay for this portfolio.

| Run | Roots using state | Payload B | Setup ms | Direct ms | Ready ms | Direct total ms | Portfolio total ms | Total speedup | Break-even pass |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| [sf1-joint](sf1-joint.json) | 16 | 342,563 | 844 | 865 | 236 | 3,490 | 1,811 | 1.93× | 2 |
| [sf1-independent](sf1-independent.json) | 15 | 295,258 | 780 | 839 | 236 | 3,397 | 1,740 | 1.95× | 2 |
| [sf10-joint](sf10-joint.json) | 16 | 4,804,776 | 5,555 | 6,430 | 1,250 | 25,778 | 10,591 | 2.43× | 2 |
| [sf10-independent](sf10-independent.json) | 15 | 4,810,889 | 5,543 | 6,311 | 1,280 | 25,267 | 10,693 | 2.36× | 2 |

Each row is a separate paired experiment with one empty cache and four passes over the same eight metadata pins. The direct and ready columns are medians of full passes. Totals sum the actual observations. Both totals include the common fixture binding time. Portfolio setup includes DuckDB parsing, type checks, Lean process startup, search, producer execution, compression, re-pricing and publication. Ready time includes a pin check on every pass. Results are fetched inside the timers and compared outside. Each trial in the JSON contains 22 pairs of direct and residual milliseconds in query order.

The independent control disables cross-root candidates while keeping the same global budget, workload and single-root choices. At SF10 sharing saved about 0.10 s over four passes compared with independent state. At SF1 the independent run was faster. The variation between direct runs is large relative to this difference. The substantial improvement here comes from reuse across repeated executions. The experiment does not establish a reliable speedup from cross-root sharing alone.

## What ran

* DuckDB 2.0.1, four threads, 4 GB DuckDB memory limit and 1 GB temporary spill limit. Both arms use the same connection, original unpartitioned files and SQL catalogue. Engine order alternates by root and pass. OS file caches were warm. No prebuilt portfolio or saved query answers enter the timed workload. These are local TPC-H queries, outside the audited TPC-H benchmark rules.
* The [Lean adapter](../../SummonDB/Portfolio/Iceberg.lean) consumes DuckDB's parsed SELECT trees, bound result types, canonical SQL and pin inventory. [Fold](../../SummonDB/Portfolio/Fold.lean) and [Lookup](https://github.com/henneberger/summondb-lean/blob/f4811bd8c1f965870a6d2e0354ccb61836d596fb/SummonDB/Portfolio/Lookup.lean) generate partials and residual SQL. The [advisor](../../SummonDB/Portfolio/Advisor.lean) uses the port from cypher-lean 42a2cfa. Each search order gets up to 256 nodes. Prices are row-based estimates with optional maintenance and a per-filter surcharge. The returned cost and lower bound are model units. Search can stop short of optimality. An extra admission pass uses measured sizes when estimates block a feasible candidate.
* [Python](https://github.com/henneberger/summondb-lean/blob/f4811bd8c1f965870a6d2e0354ccb61836d596fb/tests/duckdb/portfolio.py) supplies inventory, executes Lean's SQL via DuckDB and handles storage and timings. The frontend is restricted to the built-in catalogue and tested parameter changes. This is a separate workload entry point. DuckDB plans the physical residual queries. The existing SummonDB single-root lowerer and signed DBSP runtime are outside this measured path. See the [standalone controls](control-reproduction.md) for execution-only timings.
* SF10 admitted 15 producers for 16 roots. Q13 and Q22 share a count and existence lookup over orders. Q18 retains qualifying keys and quantities. These two producers rebuild on any change to their source pin. The remaining producers keep per-file contributions, including filtered revenue, non-null AVG denominators and supplier totals. Q2, Q3, Q10, Q11, Q16 and Q20 run directly. SF1 also shares a filtered supplier-grain producer for Q6 and Q15.
* SF10 retained 4,804,776 bytes of compressed Parquet under a 16 MiB payload budget, plus a 64,590-byte manifest. The combined benchmark process peaked at 3,499,130,880 bytes RSS. Scratch space, temporary outputs and a prior generation can coexist with the published state. The payload budget is not a process memory limit. The adapter rejects oversized generations and asks Lean to replan. Multi-terabyte execution, sustained churn and storage under concurrent readers remain unmeasured.

## Correctness and refresh

Every paired run verifies column names, types, row counts and rows in returned order, including multiplicities. Floating outputs use absolute and relative tolerance of 1e-12. Other values use exact equality. No tie reordering was needed. The [grouped aggregate proof](../../SummonDB/Rules/Aggregate/GroupedPartial.lean) covers overlapping keys and filtered non-distinct aggregates in the Lean semantics. DuckDB arithmetic, extraction and SQL generation remain trusted and tested separately.

[Transition tests](transitions.txt) use small generated lineitem snapshots with nullable inputs and the SF1 dimensions. The two numbers after replay are Q1 files reused and rebuilt. All 22 roots matched a fresh read at each step and again on replay. Append and replacement reuse the unchanged file. A changed position-delete pin invalidates all contributions from that table. Two real Puffin deletion vectors remove different rows while preserving the delete count. The tests also exercise rollback, empty filesets, compaction, interrupted publication, changed dimension identity, shifted predicates and a corrupt payload.

[Reconciliation](../../SummonDB/Adapters/Iceberg/Generation.lean) keys immutable data occurrences by UUID, path, sequence information, mapping, visibility and producer dependencies. The [publication check](../../SummonDB/Portfolio/Publish.lean) validates the transfer map, byte charge and re-observed pin before a serialized manifest replacement. Idle means no selected producer requires a build for the supplied vector. Direct routes still scan. The benchmark assumes immutable local metadata and files, one owner and a fixed policy context. Live catalog polling, concurrent leases in the executor, equality deletes, partition evolution and power-loss durability are outside this adapter. Unsupported inventory fails closed. The lease and eviction state machine is tested in Lean.

## Fixture setup

Use the repository's original-layout fixtures generated by [make_iceberg_v3.py](../../tests/duckdb/make_iceberg_v3.py) from DuckDB dbgen at SF1 and SF10. Install matching DuckDB iceberg and tpch extensions. From the repository root run

```sh
uv venv .lake/build/portfolio-env
export PYTHON=.lake/build/portfolio-env/bin/python
uv pip install --python "$PYTHON" duckdb==2.0.1 fastavro==1.14.0 pyroaring==1.2.0
tests/duckdb/bench_portfolio.sh .lake/build/duckdb-test/tpch-iceberg-v3 \
    .lake/build/duckdb-test/sf10-*/iceberg .lake/build/portfolio-results
```

For a single run pass a fixture to `tests/duckdb/portfolio.py` with `--budget` in bytes, `--runs`, `--updates-bp` for expected refresh cost as a fraction of a full build, and optionally `--independent`. The historical runs used zero updates, four passes and 16 MiB. Mutation tests are separate. [Initial runs](initial/sf10-joint.json) identified an expensive shared Q1/Q6 scan and unused capacity. [Intermediate runs](repriced/sf10-joint.json) identified a costly Q6/Q15 combination. These observations informed the pricing and search order, so the final runs are on the same workload used for tuning.
