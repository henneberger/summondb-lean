# 03 Statistics and calibration

Follow the [shared contract](shared.md) and own all 6 [assigned topics](../coverage.md#owner-03). Reconcile existing evidence with 04. Continue through all applicable items after the first milestone.

## Write scope

- Statistics/
- Tests/Statistics/

## First milestone

Audit Provider, Extended, Calibration, Hooks, IndexDive and AliasPropagation. Trace each estimate from source distribution through projection and filter into a real estimate consumed by planning. Close disconnected paths first.

## Implementation and proof obligations

Prove histogram frequency conservation, NDV bounds and exact counts for supported index probes. Preserve provenance for secondary and joint statistics. Distinguish sampled estimates from certified bounds. Validate feedback versions, handle missing statistics and show that errors or stale observations cannot supply legality evidence.

## Interfaces

Coordinate estimate inputs with 05 and capability assumptions with 12. Give 00 a fixture where feedback changes physical selection. Leave pricing and the request API to their owners.

## Acceptance and measurement

Exercise zero rows, all NULL, tied buckets, perfect correlation, skew, aliases and stale snapshots. Record estimated and observed cardinalities for each stage and the fallback path.

```sh
lake build SummonDB.Tests.Statistics.Acceptance
```
