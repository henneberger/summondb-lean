# Optimizer improvements

## Use exact Iceberg counts when available

The [DuckDB and Iceberg gap assessment](iceberg-cardinality.md) traces the existing proofs and planning paths, then outlines how to use snapshot-specific counts even when only some scans have them.

## Plan multi-engine DAGs and minimize data transfer

The execution layer can offload individual operators to a connector, including joins when both inputs share a site. The cost model already estimates broadcast and shuffle bytes. The optimizer still needs to choose where each DAG fragment runs and which intermediate results cross the network.

Extend the existing optimizer, physical policy, memo, and resource objective. Keep a single multi-root DAG throughout planning.

- Track engine capabilities, data residency, partitioning, and network links in metadata.
- Compare local execution, remote pushdown, and shipping either join input. Consider filtered keys, broadcast, and repartitioning.
- Price transfers using estimated rows, encoded widths, compression, serialization work, bandwidth, and round-trip latency.
- Plan across all roots so consumers on the same engine can reuse a shared intermediate after one transfer.
- Have connectors execute selected fragments with explicit exchanges between engines.

Prove that each selected placement respects engine capabilities and residency constraints, that distributed execution preserves every root's results and schema, and that the reported cost accounts for the transfers in the selected plan.

## Expand small frozen tables and eliminate joins

Bind small immutable enum and reference tables to shared `VALUES` nodes before optimization. Record the exact schema, rows, and snapshot identity. Use a configurable expansion threshold and invalidate prepared plans when the bound snapshot changes.

- Derive exact cardinalities, value domains, and key uniqueness from the rows.
- Evaluate filters at planning time. For example, if only status 2 means `Shipped`, replace an inner join filtered to that status with `orders.status_id = 2` when the lookup key is unique and no lookup columns are needed.
- Use membership predicates for multiple matching keys and guarded `CASE` expressions for projected labels when each key has at most one match.
- Reuse existing constant folding and join elimination rules to prune impossible matches and avoid remote lookups.

Prove that binding preserves the original scan for databases matching the declared snapshot. Keep the existing optimizer proofs universal over the bound plan. Preserve null semantics, unmatched rows according to join kind, duplicate multiplicities, row order, and output schemas.

## Roll up dependent entities before joining

Existing batch and streaming operators group child rows by parent key for joins and existence checks. Extend the optimizer to consider aggregating children before joining their parents, including across multiple levels. For example, sum line items by order, then roll order totals up by customer.

- Use certified keys, dependencies, and join predicates to determine when preaggregation preserves multiplicities. Reject rewrites when another join would change how often a child contributes.
- Carry mergeable aggregate state across levels. For averages, combine sums and non-null counts.
- Compare the cost of early aggregation with the original plan and share compatible rollups across DAG roots.

Prove equivalence for each supported join and aggregate, including duplicate children, null keys, and parents with no children. Preserve the distinction between `COUNT(*)` and `COUNT(child.id)` after a left join.

## Prove checkpoint recovery for optimized streaming DAGs

`Stream.Boundary.applyDedup_replay_later` proves that replaying a batch whose ID is still recorded leaves the boundary unchanged. Extend this guarantee to the full optimized plan under an explicit Flink-style recovery model.

- Capture source offsets, shared operator state, watermarks, and committed batch IDs at a consistent checkpoint. Prove that restoring it and replaying the remaining input reproduces uninterrupted state and materialized results at every root.
- Model interrupted sink writes, lost acknowledgements, and retries of older snapshots. State the assumptions on delivery, sink capacity, and commit behavior needed for recovered output to match fresh evaluation.
- Prove that atomic publication across roots keeps the previous version or exposes a complete new version at one common input frontier. Preserve duplicate counts and any required ordering.

Use the recovery theorems in `cypher-lean` as references, especially `Materialize/StreamTraceSound.lean`, `Materialize/RecoverySound.lean`, `Materialize/CheckedDag.lean`, and `Unified/FlinkSet.lean`.

## Prove DBSP incremental maintenance for materialized DAGs

Build on the existing signed deltas, snapshots, arrangements, and operator proofs. Extend them into a compositional DBSP algebra for the optimizer's selected multi-root plan.

- Define delta equality by net row multiplicity and prove the additive group laws. Define stream delay, differentiation, and integration with explicit initial state. Prove the inverse laws and the chain rule for incrementalizing composed operators.
- Derive maintenance steps from the existing DAG nodes. Reuse filter, inner join, distinct, and grouped aggregate proofs. Track remaining operator coverage explicitly, including outer joins, windows, and recursive plans.
- Initialize shared state once per producer and propagate each batch to every consumer. Include simultaneous changes to both sides of a join. Distinguish incremental steps from any fallback that recomputes a result.
- Prove that after every valid input prefix, maintained state agrees with fresh initialization and integrating output deltas reproduces every materialized root. Preserve multiplicities and prove exact order separately where required.
- Connect the maintained state and output deltas to the checkpoint recovery and atomic publication guarantees above.

Use the DBSP modules in `cypher-lean/CypherLean/Materialize` as references, especially `DbspGeneralized.lean`, `DbspDelta.lean`, and `DbspProgram.lean`. Keep SummonDB's DAG and execution semantics as the specification.
