# 04 — DAG infrastructure and sharing

Own graph identity, construction, traversal and certified editing for the whole product.

Read [shared instructions](shared.md) before editing. Work on main in the shared checkout. Start after the [wave 1 release](README.md#queue).

## Ownership

- `SummonDB/DAG/`
- `SummonDB/Tests/GraphCore/`

Read DAG/{Core,Inputs,Traversal,Replacement,Prune,Validation,Evaluation,Equivalence}.lean. The current relative offsets and Expansion.correct proof are the migration starting point.

Use 01’s node semantics. Publish graph services to metadata, rewrite, search and reuse owners. Coordinate representation changes with the coordinator. Agent 11 chooses sharing alternatives and you supply the graph machinery.

## Implementation sequence

1. Complete Phase 0’s stable IDs and ordered output roots. Define index translation for inserted, removed and merged nodes. Preserve repeated outputs, self-join occurrences and the single-root behavior.
2. Build reverse edge indexes, reference counts, topological traversal, reachability and cycle checks. Count repeated input edges separately. Support affected-consumer discovery for incremental analysis.
3. Implement collision-safe interning, consumer-specific replacement, replacement of all uses, subgraph extraction, pruning and compaction. Support immutable edits with precise invalidation. Reuse the existing reference traversal and remapping laws.
4. Provide evaluation and cost traversal over reachable producers once per shared execution. Expose explicit remapping evidence to 06 and 07. Measure dense fan-out, deep chains and repeated edits.

## Proof and regression gates

Prove graph validity and output preservation for each legal edit, including multiple roots. Prove compaction preserves live inputs, hash equality requires structural confirmation and incremental indexes agree with recomputation.

Test duplicate operands, two roots sharing one scan, a diamond with one rewritten edge, deliberate hash collisions, dangling inputs, cycles, empty graphs and dead producers retained by another root. Check cached execution against the independent verification module through the coordinator.

## Build and return

Create the test module below in your owned test directory.

```sh
lake build SummonDAG
lake build SummonDB.Tests.GraphCore.Acceptance
```

Return the [evidence report](shared.md#return-to-the-coordinator) for [your scope](coverage.md#owner-04). Include the exported interface other workers can consume and every outstanding obligation.
