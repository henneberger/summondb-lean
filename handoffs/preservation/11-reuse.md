# 11 Reuse, recursion and decorrelation

Follow the [shared contract](shared.md) and own all 66 [assigned topics](../coverage.md#owner-11). Reconcile existing evidence with 04. Continue through all applicable items after the first milestone.

## Write scope

- Rules/Materialization/
- Rules/Recursion/
- Rules/Decorrelation/
- Tests/Rules/Reuse/

## First milestone

Check EquivShare, SnapshotSetOp, Recursion/Laws and Decorrelation/Eliminate. Prove one shared producer can replace equivalent subgraphs without changing any root. Verify offsets, output schema and consumer behavior after compaction.

## Implementation and proof obligations

Extend guarded sharing, spool alternatives, reusable partial results, recursion unrolling and invariant predicate movement. Prove recursive claims over accumulator and frontier including duplicate policy. Implement decorrelation only where existing relational semantics represent the dependency. Preserve empty scalar results, NULL-aware anti semantics and correlation keys.

## Interfaces

Publish generic recursion laws for 14. Reuse DAG identity and compaction infrastructure. Route predicate facts to 08 and join transformations to 09. Give 05 measured producer and consumer counts. Keep cache freshness explicit.

## Acceptance and measurement

Exercise repeated roots, unequal snapshots, cyclic inputs at finite depths, duplicate frontiers, empty correlated groups and NULL membership. Measure distinct producer evaluations, frontier sizes and spool reads.

```sh
lake build SummonDB.Tests.Rules.Reuse.Acceptance
```
