# 13 — Columnar storage and pruning

Follow the [shared contract](shared.md) and reconcile [inventory section 13](../coverage.md#owner-13). Start independent audits now. Integration depends on 02 evidence and 12 access contract.

## Exclusive write scope

- `SummonDB/Storage/`
- `SummonDB/Rules/Storage/`
- `SummonDB/Tests/Storage/`

## Implementation sequence

1. Inspect Storage/Pruning and its execution caller. Identify which metadata summaries certify rejection and which merely estimate selectivity.
2. Implement certified segment exclusion, projection-aware decoding and late materialization. Preserve positions, NULL masks, duplicate rows and the entire residual for uncertain segments.
3. Expose capabilities to 12 and byte, seek and decoding estimates to 05 through the coordinator. Add safe fallback for unavailable or stale summaries.

## Acceptance

Check boundary values, empty segments, all NULL, unaligned batches, repeated row IDs and mixed safe and uncertain segments. Prove reconstruction equals ordered reference scanning.

Extend the existing acceptance target. Import any new family tests from that target and send the coordinator the exact public integration points.

```sh
lake build SummonDB.Tests.Storage.Acceptance
git diff --check -- SummonDB/Storage/ SummonDB/Rules/Storage/ SummonDB/Tests/Storage/
```

Return proof names, test inputs, before and after measurements, dependency requests and inventory dispositions using [the evidence format](shared.md#reconcile-evidence).
