# 03 — Statistics propagation and calibration

Follow the [shared contract](shared.md) and reconcile [inventory section 03](../coverage.md#owner-03). Start independent audits now. Integration depends on Phase 0.

## Exclusive write scope

- `SummonDB/Statistics/`
- `SummonDB/Tests/Statistics/`

## Implementation sequence

1. Trace collected distributions through Statistics/Collection and Profile. Identify the statistics lost between source columns, aliases and downstream predicates.
2. Propagate provenance, null fractions, composite NDV, histograms and skew through projection, selection, grouping and equijoins. Use conservative fallbacks for stale, correlated or missing observations.
3. Expose a selectivity provider to 05 through the coordinator. Add feedback updates with provenance and deterministic invalidation. Prove range, mass and fallback properties separately from empirical accuracy.

## Acceptance

Compare uniform and skewed tables with equal counts, all-NULL columns, correlated pairs and repeated sources. Report prediction error against evaluated counts and the decisions affected.

Extend the existing acceptance target. Import any new family tests from that target and send the coordinator the exact public integration points.

```sh
lake build SummonDB.Tests.Statistics.Acceptance
git diff --check -- SummonDB/Statistics/ SummonDB/Tests/Statistics/
```

Return proof names, test inputs, before and after measurements, dependency requests and inventory dispositions using [the evidence format](shared.md#reconcile-evidence).
