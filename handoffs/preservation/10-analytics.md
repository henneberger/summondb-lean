# 10 Aggregates, sets, windows and ordering

Follow the [shared contract](shared.md) and own all 64 [assigned topics](../coverage.md#owner-10). Reconcile existing evidence with 04. Continue through all applicable items after the first milestone.

## Write scope

- Rules/Aggregate/
- Rules/SetOperation/
- Rules/Window/
- Rules/Sort/
- Tests/Rules/Analytical/

## First milestone

Inspect Partial, UnionPushdown, Window/Simplify, SetOperation/Simplify and Sort/Order. Prove partial count, sum and average recombination over UNION ALL with explicit empty and NULL behavior. Carry sums and counts for averages.

## Implementation and proof obligations

Develop grouped key reduction, shared aggregate state, distinct absorption, set simplification, sort elimination, limit composition and compatible window merging. Prove group encounter order and duplicate accounting. Guard peer-sensitive frames, stable ties and per-partition limits. Reuse aggregate semantics for windows.

## Interfaces

Use 01 typing, 02 keys and 08 predicate transport. Coordinate ordered physical variants with 12. Supply 00 separate product witnesses for each affected family and avoid duplicate registrations.

## Acceptance and measurement

Test empty global and grouped aggregates, unequal partition sizes, NULL-only groups, duplicate bags, overlapping frames, tied top-N and an order-sensitive second root. Measure rows sorted, aggregate states and eliminated sorts.

```sh
lake build SummonDB.Tests.Rules.Analytical.Acceptance
```
