# SummonDB

SummonDB is a Lean database optimizer for multi-root query DAGs. A frontend
supplies a plan and source schemas. The optimizer validates the plan, explores
logical rewrites and physical choices, and returns a plan with proofs about
its semantics and cost.

## Choose an import

| Import | Use it to |
| --- | --- |
| `SummonDB.Portfolio.Advisor` | Choose shared producers and per-root routes under a byte budget. |
| `SummonDB.Optimizer.Request.Types` | Build requests, describe source capabilities and carry prepared plans. |
| `SummonDB.Optimizer.Planning` | Configure an optimizer and select a certified plan without loading execution backends. |
| `SummonDB.Optimizer` | Run plans and maintain incremental results. |
| `SummonDB` | Include additional integrations such as Iceberg. |

```lean
import SummonDB.Optimizer.Planning

open SummonDB

def planQuery (q : OptimizationRequest) :=
  let o : Optimizer := { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 } }
  o.optimize q
```

The example uses constant statistics. Applications can supply their own estimates,
resource prices and rule registry in `Optimizer`. Set query-specific choices
such as the search strategy, disabled rules and available indexes on
`OptimizationRequest`.

## Follow a query

1. [Optimize](SummonDB/Optimizer/Pipeline/Optimize.lean) checks the input DAG
   against the source schemas. Invalid input returns `none`.
2. [Candidate](SummonDB/Optimizer/Pipeline/Candidate.lean) starts with the original
   plan and builds search steps from the rule schedule and request strategy.
   [Physical availability](SummonDB/Physical/Availability.lean) filters possible
   implementations using source indexes and input ordering.
3. [Objective](SummonDB/Optimizer/Objective.lean) prices resources with optional
   update and feedback adjustments. The search compares candidate prices.
4. [OptimizationResult](SummonDB/Optimizer/Result/Core.lean) records the selected
   DAG, policy and certificate. The price cannot exceed the initial candidate's
   price. A complete certificate proves optimality among candidates reachable
   through the configured steps. The steps and physical depth limit that set.

## Extend the optimizer

- Put frontend lowering outside the optimizer. Use `IR`, `Semantics` and `DAG`
  for shared operators, their meaning and graph invariants.
- Put proven facts in `Metadata` and estimates in `Statistics`. Use facts to
  justify rewrites and estimates to rank alternatives.
- Add transformations under `Rules/<family>` and register them with the family.
  `Rewrite` owns the shared rule interfaces. `Search` operates on candidates
  without importing the catalog.
- Add implementation choices in `Physical`. Keep source-specific code in
  `Storage` and runtime dispatch in `Optimizer/Execution`. A new physical
  decision needs eligibility, pricing and execution correctness checks.

## Verify changes

```sh
lake build SummonDB.Tests.Architecture.Request SummonDB.Tests.Architecture.Planning
lake build SummonDB.Tests.Architecture SummonDB.Tests.ArchitecturePipeline
```

The first command checks the public import boundaries. The second checks layer
dependencies and exercises the pipeline against enumerated alternatives.
Run `lake build` for all default targets. See [improvements.md](improvements.md)
for planned optimizer features.

## Plan Iceberg workloads

Batch provisioning and continuous profiling both call
[`Workload.optimize`](SummonDB/Adapters/Iceberg/Workload.lean). A batch
preserves each root slot and supplies repeat counts. A live request groups
completed observations by shape and supplies measured service costs. Both
use the same producer catalog, generation keys, file reconciliation,
[admission and scheduling](SummonDB/Portfolio/Advisor.lean) and reader
assignment. Prebuilding excludes setup from the serving objective. Live
admission accounts for cache coverage and foreground contention.

The [dispatcher](SummonDB/Portfolio/Online.lean) rematches the incoming
binding against that catalog. Both inputs of a paired reader must match
the published programs, table identities and file versions. The
[cross-adapter test](tests/duckdb/portfolio_joint_factors_test.py) builds
through the batch API, resumes from live observations and changes each
input separately.

### Bound graph diagnostics

[`OptimizationRequest.ofRoots`](SummonDB/Optimizer/Workload.lean) accepts
ordered graphs bound against one catalog. The Iceberg registry offers shared
scans, domains, projections, runtime filters and metadata aggregates to the
standard optimizer. [State admission](SummonDB/Portfolio/DAG.lean) considers
shared internal nodes of the selected graph. The byte limit applies to
estimated retained output. Graph offsets are local to this optimization.

Build with `lake build icebergPortfolio SummonDB.Tests.Workload`. Run
`python3 tests/duckdb/portfolio_workload_test.py` for the bound-wire example.
The `icebergPortfolio workload` command reads one JSON object with ordered
roots, table pins, a byte budget and a repeat count. Each root supplies native
node instructions and an explicit mapping from local scan IDs to pinned
table names. Only combine roots from the same binding environment, including
column order and literal encodings. The adapter checks schema and row counts
but cannot authenticate an external binding from the wire.

For the SF10 bound fixtures, run
`bash tests/duckdb/stream_probe.sh "$INPUT_DIR" normalize stats`. This checks
synthetic updates against all 22 roots. The reference prebuild substitutes
selected values for an immutable database. The graph probe and durable
planner share admission. The SQL planner uses typed graph domain matching
for stable temporal predicates and SQL rules for the remaining producer
families. Arbitrary graph cuts have no durable Parquet lowering yet.

## Benchmark a portfolio of Iceberg queries

The [Iceberg portfolio benchmark](benchmark-results/portfolio/varying/README.md)
uses Lean to find and price partial aggregates and shared lookups across all
22 TPC-H queries. It compares independent and joint admission, including
the cost of building state, and tests refresh across Iceberg v3 snapshots.

The [continuous Iceberg workload](benchmark-results/portfolio/online/README.md)
starts empty and learns reusable state from completed queries while DuckDB
continues serving new bindings through a shared HTTP cache.
