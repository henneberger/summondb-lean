# 15 — Streaming and incremental execution

Own incremental execution laws, temporal behavior and stateful implementation alternatives.

Read [shared instructions](shared.md) before editing. Work on main in the shared checkout. Start after the [wave 4 release](README.md#queue).

## Ownership

- `SummonDB/Stream/`
- `SummonDB/Rules/Stream/`
- `SummonDB/Tests/Stream/`

Inspect reference IR/{Updates,Stream,ZSet}.lean, Materialize/DbspDelta and the streaming catalog. Create Stream/Updates.lean for the initial snapshot and update relation.

Use 01’s batch semantics, 02’s certified keys, 05’s state costs, 11’s reuse and 12’s implementation interface. Agent 13 owns storage primitives. Coordinate capability and time contracts through the coordinator.

## Implementation sequence

1. Define snapshots, batches, signed multiplicities, insertions, deletions, upserts and delivery assumptions. Specify the state invariant and observable result at each committed boundary.
2. Derive incremental filters, projections, joins, grouping, distinct and set operations. Account for simultaneous changes to both sides and multiple occurrences of the same producer.
3. Handle time windows, watermark advancement, late data, temporal joins, retention and state eviction. Require proofs of any monotonicity or completeness assumption used to suppress retractions.
4. Offer incremental, recomputation, shared-state and materialization alternatives. Specify replay, recovery, state migration, checkpoint and sink semantics where the backend contract supports them.

## Proof and regression gates

Prove applying the delta and reading the new state matches batch evaluation on the updated snapshot. Prove legal eviction and replay properties under declared delivery guarantees. Avoid unconditional exactly-once claims.

Test deletes of duplicate rows, simultaneous join updates, empty groups, out-of-order timestamps, late retractions, watermark ties, overlapping windows, replayed batches and shared state with different consumer retention needs.

## Build and return

Build the specific modules you change. Confirm the coordinator registered your new directory in Lake before starting. Create the test module below in your owned test directory.

```sh
lake build SummonDB.Stream.Updates
lake build SummonDB.Tests.Stream.Acceptance
```

Return the [evidence report](shared.md#return-to-the-coordinator) for [your scope](coverage.md#owner-15). Include the exported interface other workers can consume and every outstanding obligation.
