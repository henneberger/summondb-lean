# 12 Physical policies and access paths

Follow the [shared contract](shared.md) and own all 78 [assigned topics](../coverage.md#owner-12). Reconcile existing evidence with 04. Continue through all applicable items after the first milestone.

## Write scope

- Physical/
- Rules/Physical/
- Rules/Access/
- Tests/Physical/

## First milestone

Trace PolicyExt, Access/IndexScan, Aggregate/Streaming, Join/Kinds and Ordering to the active Policy. Consolidate disconnected variants into eligible choices with an execution refinement theorem for each.

## Implementation and proof obligations

Develop verified scan, lookup, join, streaming aggregation, exchange and ordering alternatives in priority order. Prove eligibility guards, duplicate stability, NULL semantics and ordered fallback under missing evidence or memory caps. Distinguish an available algorithm from one reachable under a policy. Keep logical access rewrites in Rules and execution in Physical.

## Interfaces

Publish capability contracts for 13 and 15. Physical cannot import Storage or Stream. Give 00 the policy enumeration, dispatch equations, execution proofs and enabled controls. Use 05 for all prices.

## Acceptance and measurement

Test stale indexes, duplicate matches, missing lookups, incompatible ordering, caps and shared builds. Show policy-dependent choices at two prices and record probes, buffered rows and fallback frequency.

```sh
lake build SummonDB.Tests.Physical.Acceptance
```
