# Preservation and catalog implementation wave

Start after the previous [wave](../next/README.md) has stopped writing and its integration outcome has been recorded. These briefs authorize implementation when dispatched. They do not launch workers.

The first release goal is a Lean theorem connecting successful validation to every evaluated output, including physical execution. The second is a reproducible accounting of all [509 topics](../coverage.md). Use that accounting to drive the remaining implementation. Treat previous estimates, worker exit codes and staged changes as unverified.

## Dispatch on main

Read the [shared contract](shared.md) before assigning any work. Use agy with gemini-4-neon-medium, one writer per brief, the same checkout and a fresh external report directory. Run at most 12 workers concurrently. Stagger heavy Lake builds. The numbers match inventory owners. Assignments 01 and 04 have cross-cutting responsibilities and no separate topic IDs.

| Stage | Brief | Topics | Release to other workers |
|---|---|---:|---|
| Start | [00 Integration](00-coordinator.md) | — | Baseline, ownership and build status |
| A | [01 Type preservation](01-preservation.md) | — | Conformance, operator and validation proofs |
| A | [04 Coverage](04-coverage.md) | — | Evidence format, inventory audit and baseline |
| A | [02 Certified analysis](02-metadata.md) | 1 | Reusable facts and refresh laws |
| A | [03 Statistics](03-statistics.md) | 6 | Provenance and estimate interfaces |
| A | [05 Resources](05-cost.md) | 2 | Resource accounting and price laws |
| A | [06 Alternatives](06-rewrite.md) | 1 | Certified offers and traversal laws |
| A | [07 Search](07-search.md) | 2 | Search certificates and accounting |
| B | [08 Scalars](08-scalar.md) | 54 | Scalar laws and predicate transport |
| B | [09 Joins](09-joins.md) | 26 | Join graph alternatives |
| B | [10 Analytics](10-analytics.md) | 64 | Aggregate, set, window and ordering rules |
| B | [11 Reuse](11-reuse.md) | 66 | Shared subplans, recursion and decorrelation |
| B | [12 Physical](12-physical.md) | 78 | Eligible policies and execution proofs |
| C | [13 Storage](13-storage.md) | 94 | Proven access capabilities |
| C | [14 Graph](14-graph.md) | 42 | Relational expansion specializations |
| C | [15 Maintenance](15-stream.md) | 73 | Incremental execution proofs |
| Finish | [00 Integration](00-coordinator.md) | — | Product tests, final audit and release report |

00 runs at start, at integration checkpoints and at finish. Release B when 01 has published the semantic contracts, 04 the report format and 06 the offer interfaces. Release C after 11 and 12 publish recursion and capability contracts. A release means the named interfaces compile and the owner has recorded their signatures and stability. Workers may continue independent proofs after releasing interfaces. Reuse existing interfaces when possible. Schedule another turn for 04 after 00 wires the product witnesses.

## Dispatch prompt

Supply the selected file, report location and actual baseline in place of the placeholders.

> Work directly on main in /Users/henneberger/summondb-lean. Read handoffs/preservation/README.md, shared.md in that directory and HANDOFF_PATH in full. Implement the entire assigned area. Inspect both local references and the current checkout. Preserve concurrent edits. Follow the ownership boundaries. Continue through proofs, negative controls, integration fixtures and all applicable inventory items. Run targeted builds. Report against BASELINE in REPORT_PATH or return the complete evidence in your final response if the path is unavailable. Do not delegate, commit or change branches.

Check that each worker can write its assigned files and report through permitted tools. If a tool denies a write, capture the exact denial and inspect the actual diff. Recover the report through the final response or a permitted location. Reassign unfinished work only after the original writer exits. Never infer completion from an empty log or a successful process exit.
