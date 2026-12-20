# 05 Resource pricing and feedback

Follow the [shared contract](shared.md) and own all 2 [assigned topics](../coverage.md#owner-05). Reconcile existing evidence with 04. Continue through all applicable items after the first milestone.

## Write scope

- Cost/
- Tests/Resources/

## First milestone

Check Accounting/MultiRoot, Accounting/Policy, Operators/Physical and Pricing against the selected policy. Prove shared producers are charged according to actual materialization, including repeated roots and unused nodes.

## Implementation and proof obligations

Implement guarded parallelism and memory-grant feedback within the existing resource model. Specify observation identity, invalidation, caps, memory pressure and spill behavior. Prove deterministic pricing under a fixed observation snapshot, monotonicity for supported weights and sound lower bounds for 07. Distinguish peak live memory from cumulative work.

## Interfaces

Use 03 estimates. Publish cost terms for 12 and 13 without importing execution layers. Give 00 the objective and cache agreement theorem. An updated feedback snapshot must invalidate dependent prices.

## Acceptance and measurement

Compare a shared producer against two copies, zero weights, ties, a spill threshold and stale feedback. Record resource vectors and show which weights reverse a policy choice.

```sh
lake build SummonDB.Tests.Resources.Acceptance
```
