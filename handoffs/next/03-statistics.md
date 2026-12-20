# 03 Statistics propagation and calibration

Own the full area under the [shared contract](shared.md), including [inventory 03](../coverage.md#owner-03) with 6 assigned topics. Use Cost, Statistics and catalog 18-cost as starting points in the two reference repositories. Check their assumptions against local semantics.

## Authority and boundaries

- `SummonDB/Statistics/`
- `SummonDB/Tests/Statistics/`

Design and implement across these directories. Split modules, remove duplication, strengthen proofs, tune execution and repair regressions as needed. Choose the order by impact and dependencies. The first deliverable sets direction and leaves the rest of the area in scope. Continue through the applicable inventory and additional gaps discovered locally. Keep interfaces compatible for parallel consumers and route cross-layer changes to [00](00-coordinator.md).

## Existing integration points

Start with Statistics/Collection, Propagation, Selectivity, Histogram and Frequency. Use the existing distributions and provenance mechanisms under Statistics.

## Implementation and proof obligations

Carry measured NULL mass and distinct counts through a projected alias and selective predicate. Establish bounds and explicit fallbacks for unknown or empty samples. Prove mass conservation where exact.

Handle composite keys, conditional selectivity, correlation, skew, equijoins and grouping. Add feedback with source identity and invalidation. Supply 05 with a provider compatible with existing Stats through 00. Never turn an estimate into a legality premise.

## Acceptance and measurement

Compare uniform and skewed tables with equal counts, all-NULL columns, correlated pairs and repeated sources. Report prediction error against evaluated counts and the decisions affected.

Record actual versus predicted counts and absolute errors on uniform and skewed fixtures. Provide a reproducible fixture with expected behavior and rejected cases. Include new tests from your acceptance module. Test independently when another owner has a broken dependency. Check axioms and return the evidence rows required by [shared.md](shared.md).

```sh
lake build SummonDB.Tests.Statistics.Acceptance
git diff --check -- SummonDB/Statistics/ SummonDB/Tests/Statistics/
```
