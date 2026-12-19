# 15 — Incremental execution and maintenance

Follow the [shared contract](shared.md) and reconcile [inventory section 15](../coverage.md#owner-15). Start independent audits now. Integration depends on 01 semantics, 04 identities and 11 reuse.

## Exclusive write scope

- `SummonDB/Stream/`
- `SummonDB/Rules/Stream/`
- `SummonDB/Tests/Stream/`

## Implementation sequence

1. Inspect Stream/Updates, signed deltas and the existing snapshot invariants. Classify the observation guaranteed by each theorem.
2. Extend maintenance to joins, distinct counts and grouped aggregates. Track deletion underflow, duplicate multiplicities, NULLs and shared arrangements. Prove invariants by induction over updates.
3. Cost refresh versus incremental maintenance using 05. Integrate only under a released observation contract. Require an explicit restoration proof before using permutation results for ordered output.

## Acceptance

Replay inserts, deletes, empty batches, cancellation, simultaneous edits to both join inputs and multiple roots. Compare each prefix with a fresh snapshot and measure state growth.

Extend the existing acceptance target. Import any new family tests from that target and send the coordinator the exact public integration points.

```sh
lake build SummonDB.Tests.Stream.Acceptance
git diff --check -- SummonDB/Stream/ SummonDB/Rules/Stream/ SummonDB/Tests/Stream/
```

Return proof names, test inputs, before and after measurements, dependency requests and inventory dispositions using [the evidence format](shared.md#reconcile-evidence).
