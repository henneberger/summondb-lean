# Parallel optimizer handoffs

Start with [Phase 0](00-coordinator.md). The coordinator completes that work on main and publishes the passing interface checks before releasing assignments. These documents describe work to do. They grant no claim of completed coverage.

## Dispatch

Give each implementer [the shared instructions](shared.md), one assignment below and its section of the [coverage inventory](coverage.md). Keep one active writer per assignment. The files are the same for native, Astra and agy workers. Use only workers that are actually available.

> Work in /Users/henneberger/summondb-lean on main. Read handoffs/shared.md and the assigned brief linked below. Confirm your write scope and the coordinator’s published interfaces. Own the entire assignment through proofs, tests, integration support and measured checks. Continue across milestones without waiting for routine approvals. Return the evidence requested in shared.md. Do not delegate further.

Append the exact brief path, released interface names and any unresolved dependencies to that message.

## Queue

| Wave | Assignment | Release when available |
|---|---|---|
| 1 | [01 Semantics and types](01-semantics.md) | Frozen operator signatures and result contracts |
| 1 | [02 Metadata and constraints](02-metadata.md) | Schema and property interfaces |
| 1 | [03 Statistics](03-statistics.md) | Column identity and statistics interfaces |
| 1 | [04 DAG infrastructure](04-dag.md) | Node ID and output mapping interfaces |
| 2 | [05 Resources and cost](05-cost.md) | Statistics propagation and DAG sharing contracts |
| 2 | [06 Rewrite engine and HEP](06-rewrite.md) | Replacement, observation and proof interfaces |
| 2 | [07 Memo and search](07-search.md) | Alternative, requirement, score and budget contracts |
| 2 | [08 Scalar, predicate and projection rules](08-scalar.md) | Scalar traversal, NULL laws and domain interfaces |
| 3 | [09 Join optimization](09-joins.md) | Schema remapping, keys and alternative submission |
| 3 | [10 Analytical operators](10-analytics.md) | Aggregate, ordering and frame contracts |
| 3 | [11 Decorrelation, recursion and reuse](11-reuse.md) | Binding, iteration and multi-output interfaces |
| 3 | [12 Physical implementation and access](12-physical.md) | Physical refinement and resource interfaces |
| 4 | [13 Columnar and storage](13-storage.md) | Access provider and exact residual interfaces |
| 4 | [14 Graph specialization](14-graph.md) | Relational recursion and join providers |
| 4 | [15 Streaming and incremental execution](15-stream.md) | Update, time, reuse and refinement contracts |

With three slots, start 01, 04 and 02. Queue 03 for the first free slot. Then release the earliest ready work, prioritizing 06, 07 and 05. With four slots, start the full first wave. Later waves can overlap once their dependencies compile. The coordinator handles integration continuously and audits every wave. A worker retains ownership until it returns the assignment or explicitly transfers it.

## Integration order

1. Prove the existing test suite still passes with the shared contracts. Integrate the foundational analyses and check overlapping consumers.
2. Run identical alternatives through HEP, exact DP and bounded DP. Compare small exact searches to the independent oracle.
3. Integrate rule families one at a time. Check each alone, then in combination with prior families, under the same cost objective.
4. Require physical and specialized implementations to refine the relational result. Re-run the coverage audit and report remaining gaps by ID.
