# 13 Columnar execution and pruning

Follow the [shared contract](shared.md) and own all 94 [assigned topics](../coverage.md#owner-13). Reconcile existing evidence with 04. Continue through all applicable items after the first milestone.

## Write scope

- Storage/
- Rules/Storage/
- Tests/Storage/

## First milestone

Extend Storage/Pruning/Segments, Decisions, Ordering and Scan. Prove compound exclusion implies no row passes the original predicate. Preserve the full residual for uncertain evidence and invalid summaries.

## Implementation and proof obligations

Prioritize page and segment pruning, dictionary filters, candidate intersections, late decoding and projected reconstruction. Prove stable positions and aligned NULL masks through reconstruction. Verify skip decisions against the exact snapshot. Separate modelable operations from hardware, text, spatial and vector techniques that require additional semantics.

## Interfaces

Implement capabilities against 12’s contract. Supply 00 execution and fallback equations. Send byte and seek counts to 05. Keep any Rules/Storage modules independent of Storage imports.

## Acceptance and measurement

Test all-NULL pages, inclusive endpoints, repeated positions, empty and misaligned batches, stale summaries and uncertain disjunctions. Record pages skipped, bytes decoded, residual tests and ordered output equality.

```sh
lake build SummonDB.Tests.Storage.Acceptance
```
