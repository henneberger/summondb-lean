# Certified optimizer implementation wave

Use [the shared contract](shared.md) and one numbered assignment. Architecture baseline `b31474b` already has a certified optimizer. Extend it in place. The older assignments above this directory are historical. [Catalog ownership](../coverage.md) remains the single ID list. All 509 distinct IDs matched the reference TSV at dispatch. This measures scope only.

## Dispatch on main

Run agy with `--model gemini-4-neon-medium` from `/Users/henneberger/summondb-lean`. Use one writer per brief. Pass the exact path, baseline status and a private report location outside the repository. Share the checkout and Lake cache. Limit simultaneous Lean builds to avoid exhausting memory.

| Sequence | Logical foundations | Planning and execution | Graph and reuse |
|---|---|---|---|
| 1 | [01 Semantics](01-semantics.md) | [03 Statistics](03-statistics.md) | [04 DAG](04-dag.md) |
| 2 | [02 Metadata](02-metadata.md) | [05 Resources](05-cost.md) | [07 Search](07-search.md) |
| 3 | [06 Alternatives and HEP](06-rewrite.md) | [12 Physical policy](12-physical.md) | [11 Reuse](11-reuse.md) |
| 4 | [08 Scalars](08-scalar.md) | [13 Storage](13-storage.md) | [14 Recursive graph rules](14-graph.md) |
| 5 | [09 Joins](09-joins.md) | [15 Maintenance](15-stream.md) | [10 Analytics](10-analytics.md) |

Each column is an independent queue. Existing contracts allow work to start before an adjacent queue finishes. Check available reports, build against current signatures and report unresolved dependencies to [00 Integration](00-coordinator.md). Only 00 changes shared entry points, the standard schedule and central guards. Run 00 after the queues drain. A worker process exiting successfully does not certify its output.

## First product check

Read `SummonDB/Tests/ArchitecturePipeline.lean` and `SummonDB/Tests/Execution.lean`. Follow a request from validation to a priced candidate to ordered execution. Every new feature must identify its place on this path, the theorem that justifies it and a fixture that reaches it. Give 00 the input, enabled rule IDs or policy, expected change and negative control.
