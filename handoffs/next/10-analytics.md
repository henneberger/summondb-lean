# 10 Aggregation, sets, windows and ordering

Own the full area under the [shared contract](shared.md), including [inventory 10](../coverage.md#owner-10) with 64 assigned topics. Use AggTwoPhase, WindowRewrite, UnionPullup and catalog 09-agg through 12-win as starting points in the two reference repositories. Check their assumptions against local semantics.

## Authority and boundaries

- `SummonDB/Rules/Aggregate/`
- `SummonDB/Rules/Window/`
- `SummonDB/Rules/Sort/`
- `SummonDB/Rules/SetOperation/`
- `SummonDB/Tests/Rules/Analytical/`

Design and implement across these directories. Split modules, remove duplication, strengthen proofs, tune execution and repair regressions as needed. Choose the order by impact and dependencies. The first deliverable sets direction and leaves the rest of the area in scope. Continue through the applicable inventory and additional gaps discovered locally. Keep interfaces compatible for parallel consumers and route cross-layer changes to [00](00-coordinator.md).

## Existing integration points

Start with Rules/Aggregate/Union, Reduce and Registry, Sort/Limit and Sort/Registry. Existing aggregate.reduce peels unbounded order for global groups.

## Implementation and proof obligations

Turn a proved partition or branch law into a certified candidate using existing aggregate semantics. Prove correct empty and NULL handling and retain any required order on a second output.

Develop partial aggregation, key reductions, set-operation rewrites, safe sort and slice motion, and frame-compatible window sharing. Use sum and non-null count for AVG. Guard DISTINCT, filters and ties. Report missing state types instead of inventing operators.

## Acceptance and measurement

Check unequal partitions, NULL-only groups, empty global aggregates, order ties, nonzero offsets, duplicate-sensitive set operations and two consumers requiring different orders.

Measure rows entering grouping and sort, state sizes and eligibility across partition sizes. Provide a reproducible fixture with expected behavior and rejected cases. Include new tests from your acceptance module. Test independently when another owner has a broken dependency. Check axioms and return the evidence rows required by [shared.md](shared.md).

```sh
lake build SummonDB.Tests.Rules.Analytical.Acceptance
git diff --check -- SummonDB/Rules/Aggregate/ SummonDB/Rules/Window/ SummonDB/Rules/Sort/ SummonDB/Rules/SetOperation/ SummonDB/Tests/Rules/Analytical/
```
