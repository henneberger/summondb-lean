# 15 Incremental maintenance and delivery

Follow the [shared contract](shared.md) and own all 73 [assigned topics](../coverage.md#owner-15). Reconcile existing evidence with 04. Continue through all applicable items after the first milestone.

## Write scope

- Stream/
- Rules/Stream/
- Tests/Stream/

## First milestone

Review Updates/Delta, Filter, Distinct, Join, Snapshot and Delivery. Prove a supported update path agrees with recomputation after every valid batch. State precisely how signed changes reconstruct ordered output.

## Implementation and proof obligations

Develop append-only promotion, cancellation, distinct threshold changes, join deltas including simultaneous updates, shared state and incremental aggregates. Prove initialization and inductive maintenance invariants. Require valid retractions, stable keys and snapshot identity where needed. Treat event-time guarantees as conditional on actual time semantics.

## Interfaces

Use 12 capability contracts and 11 sharing facts where import boundaries allow. Give 00 backend eligibility, stale-state fallback and execution proofs. Coordinate maintenance price terms with 05. Keep Rules/Stream independent of Stream imports.

## Acceptance and measurement

Exercise empty batches, delete and reinsert, duplicate transitions through zero, NULL keys, simultaneous updates, replay and stale snapshots. Compare each ordered result with full evaluation. Record state size, touched rows and recomputations.

```sh
lake build SummonDB.Tests.Stream.Acceptance
```
