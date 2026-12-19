# 13 — Columnar and storage optimization

Own storage-level kernels and columnar optimization alternatives behind the physical access interface.

Read [shared instructions](shared.md) before editing. Work on main in the shared checkout. Start after the [wave 4 release](README.md#queue).

## Ownership

- `SummonDB/Storage/`
- `SummonDB/Rules/Storage/`
- `SummonDB/Tests/Storage/`

Inspect reference IR/Storage.lean, ColumnarPlannerRules, ColumnarPrewhereRules and the access and columnar catalog sections. Create Storage/Pruning.lean for the first certified segment decisions.

Consume 12’s access and residual contracts. Supply observations to 03 and operation counters to 05. Agent 08 owns logical column demand. Agent 12 owns physical access dispatch and generic index choices.

## Implementation sequence

1. Represent row occurrences, selection masks, segment metadata, dictionary mappings, compressed blocks and snapshot visibility. Define decoding, late lookup and reconstruction laws.
2. Implement partition exclusion, min/max pruning, zone maps, Bloom and bitmap filters, dictionary comparison, residual checks and deferred payload access. Preserve complete occurrence identity across columns.
3. Develop vectorized filtering, aggregation, compressed evaluation and selective reads. Treat specialized search, distance and reranking topics with explicit exactness and tie contracts.
4. Propose scan alternatives with capability predicates, fallback paths, byte counts, decode work and residuals. Report any engine-specific capability absent from the closed IR instead of introducing a proprietary logical node.

## Proof and regression gates

Prove safe pruning excludes no accepted row, masks preserve duplicates and reconstruction refines reference scans. Require completeness of the retained prefix before accepting exact Top-K. Separate approximate retrieval claims.

Test all-NULL blocks, boundary values, repeated identical rows, stale metadata, false positives, duplicate dictionary codes, sparse masks, deleted rows and tied rankings. Compare against full decoding and report rows and bytes skipped.

## Build and return

Build the specific modules you change. Confirm the coordinator registered your new directory in Lake before starting. Create the test module below in your owned test directory.

```sh
lake build SummonDB.Storage.Pruning
lake build SummonDB.Tests.Storage.Acceptance
```

Return the [evidence report](shared.md#return-to-the-coordinator) for [your scope](coverage.md#owner-13). Include the exported interface other workers can consume and every outstanding obligation.
