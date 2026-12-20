# 15 Incremental maintenance and snapshots

Own the full area under the [shared contract](shared.md), including [inventory 15](../coverage.md#owner-15) with 73 assigned topics. Use StreamSkewSalting, Materialize and 17-stream as starting points in the two reference repositories. Check their assumptions against local semantics.

## Authority and boundaries

- `SummonDB/Stream/`
- `SummonDB/Rules/Stream/`
- `SummonDB/Tests/Stream/`

Design and implement across these directories. Split modules, remove duplication, strengthen proofs, tune execution and repair regressions as needed. Choose the order by impact and dependencies. The first deliverable sets direction and leaves the rest of the area in scope. Continue through the applicable inventory and additional gaps discovered locally. Keep interfaces compatible for parallel consumers and route cross-layer changes to [00](00-coordinator.md).

## Existing integration points

Start with Stream/Updates/Delta, Filter, Snapshot and Delivery. Distinguish signed multiplicity and ordered snapshot semantics. Read the execution contract without importing Optimizer.

## Implementation and proof obligations

Derive a join delta law including the cross term for simultaneous changes. Prove the update invariant against a fresh snapshot and preserve multiplicity. Give a counterexample to omitting the cross term.

Extend maintenance to distinct transitions, grouped aggregates, deletions and shared arrangements. Prove update-prefix invariants and fallback on underflow or stale state. Supply 00 with an order-restoration proof before execution integration. Route refresh cost data to 05.

## Acceptance and measurement

Replay inserts, deletes, empty batches, cancellation, simultaneous edits to both join inputs and multiple roots. Compare each prefix with a fresh snapshot and measure state growth.

Measure state growth and update work against full recomputation over a fixed trace. Provide a reproducible fixture with expected behavior and rejected cases. Include new tests from your acceptance module. Test independently when another owner has a broken dependency. Check axioms and return the evidence rows required by [shared.md](shared.md).

```sh
lake build SummonDB.Tests.Stream.Acceptance
git diff --check -- SummonDB/Stream/ SummonDB/Rules/Stream/ SummonDB/Tests/Stream/
```
