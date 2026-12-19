# 05 — Resource estimates and shared costs

Follow the [shared contract](shared.md) and reconcile [inventory section 05](../coverage.md#owner-05). Start independent audits now. Integration depends on 03 estimates and 04 demand mapping.

## Exclusive write scope

- `SummonDB/Cost/`
- `SummonDB/Tests/Resources/`

## Implementation sequence

1. Inspect Cost/Accounting, Pricing and Operators/Resources. Trace a node estimate through the all-nodes, serial and shared accounting proofs.
2. Seed demand from the ordered root list. Separate a shared producer charge from per-consumer reads and materialization. Derive single-output compatibility and bounds for shared build memory, I/O and latency.
3. Supply 07 admissible remaining-cost bounds and 12 common resource constructors. Add calibrated grant and parallelism feedback without changing the semantic contract. Preserve one tabulation per analysis.

## Acceptance

Use two roots sharing a costly join, repeated roots, unreachable scans, zero weights and a memory-price reversal. Prove monotonicity with fixed estimates and count estimate calls.

Extend the existing acceptance target. Import any new family tests from that target and send the coordinator the exact public integration points.

```sh
lake build SummonDB.Tests.Resources.Acceptance
git diff --check -- SummonDB/Cost/ SummonDB/Tests/Resources/
```

Return proof names, test inputs, before and after measurements, dependency requests and inventory dispositions using [the evidence format](shared.md#reconcile-evidence).
