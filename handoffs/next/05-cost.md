# 05 Resource accounting and bounds

Own the full area under the [shared contract](shared.md), including [inventory 05](../coverage.md#owner-05) with 2 assigned topics. Use Cost and catalog 18-cost as starting points in the two reference repositories. Check their assumptions against local semantics.

## Authority and boundaries

- `SummonDB/Cost/`
- `SummonDB/Tests/Resources/`

Design and implement across these directories. Split modules, remove duplication, strengthen proofs, tune execution and repair regressions as needed. Choose the order by impact and dependencies. The first deliverable sets direction and leaves the rest of the area in scope. Continue through the applicable inventory and additional gaps discovered locally. Keep interfaces compatible for parallel consumers and route cross-layer changes to [00](00-coordinator.md).

## Existing integration points

Start with Cost/Resources/Vector, Pricing/Weights, Pricing/Plans, Accounting/Policy and Bounds/Lower. Physical.Estimates consumes Node.resourceEstimate. Keep one resource price.

## Implementation and proof obligations

Derive multi-root demand with separate producer and per-consumer charges. Compare the existing allNodes baseline on a shared join. Preserve compatibility for the default policy and prove the claimed single-output reduction under explicit conditions.

Extend shared memory, I/O, latency, grants and parallelism estimates. Consume 03 through Stats. Supply 12 with resource constructors and 07 with admissible bound statements parameterized by a future-cost premise. Route changes to the active objective through 00.

## Acceptance and measurement

Use two roots sharing a costly join, repeated roots, unreachable scans, zero weights and a memory-price reversal. Prove monotonicity with fixed estimates and count estimate calls.

Count estimator calls and compare priced resource vectors for reuse and recomputation. Provide a reproducible fixture with expected behavior and rejected cases. Include new tests from your acceptance module. Test independently when another owner has a broken dependency. Check axioms and return the evidence rows required by [shared.md](shared.md).

```sh
lake build SummonDB.Tests.Resources.Acceptance
git diff --check -- SummonDB/Cost/ SummonDB/Tests/Resources/
```
