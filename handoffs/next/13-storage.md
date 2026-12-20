# 13 Columnar access and certified pruning

Own the full area under the [shared contract](shared.md), including [inventory 13](../coverage.md#owner-13) with 94 assigned topics. Use ColumnarPrewhereRules, LateMaterialize and 19-col as starting points in the two reference repositories. Check their assumptions against local semantics.

## Authority and boundaries

- `SummonDB/Storage/`
- `SummonDB/Rules/Storage/`
- `SummonDB/Tests/Storage/`

Design and implement across these directories. Split modules, remove duplication, strengthen proofs, tune execution and repair regressions as needed. Choose the order by impact and dependencies. The first deliverable sets direction and leaves the rest of the area in scope. Continue through the applicable inventory and additional gaps discovered locally. Keep interfaces compatible for parallel consumers and route cross-layer changes to [00](00-coordinator.md).

## Existing integration points

Start with Storage/Pruning/Segments, Decisions, Ordering and Scan. The execution dispatcher already uses scanSegments_eq_filter for certified sources.

## Implementation and proof obligations

Extend safe exclusion to a new compound predicate or column summary. Prove skipped segments have no accepted rows and evaluate the full residual when evidence is incomplete.

Develop projection-aware decoding and late materialization with stable row positions, aligned NULL masks and verified reconstruction. Expose a capability and fallback to 12 through 00. Keep modeled byte and seek pricing in 05. Verify stale metadata cannot license an exclusion.

## Acceptance and measurement

Check boundary values, empty segments, all NULL, unaligned batches, repeated row IDs and mixed safe and uncertain segments. Prove reconstruction equals ordered reference scanning.

Record segments inspected, columns read, rows decoded and residual tests. Provide a reproducible fixture with expected behavior and rejected cases. Include new tests from your acceptance module. Test independently when another owner has a broken dependency. Check axioms and return the evidence rows required by [shared.md](shared.md).

```sh
lake build SummonDB.Tests.Storage.Acceptance
git diff --check -- SummonDB/Storage/ SummonDB/Rules/Storage/ SummonDB/Tests/Storage/
```
