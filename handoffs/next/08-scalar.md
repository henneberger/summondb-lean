# 08 — Scalar, predicate and projection rules

Follow the [shared contract](shared.md) and reconcile [inventory section 08](../coverage.md#owner-08). Start independent audits now. Integration depends on 01 NULL laws and 02 domains.

## Exclusive write scope

- `SummonDB/Rules/Expression/`
- `SummonDB/Rules/Predicate/`
- `SummonDB/Rules/Projection/`
- `SummonDB/Tests/Rules/Scalar/`

## Implementation sequence

1. Inspect Rewrite/Walk and Rules/Predicate/Conditions, Remap and Filter. Classify each proposed law by exact value or filter acceptance.
2. Extend contradiction propagation to ranges, equality chains and NULL-sensitive implications. Add guarded substitution and projection composition with column remapping and expression growth budgets.
3. Expose general predicate implication and column transport to 09 and 14. Use the existing Scalar hooks and supply schedule-ready rules to 00. Check idempotence and repeated visits.

## Acceptance

Exercise NOT UNKNOWN, nullable self equality, conflicting ranges, noninjective projections and conditions shared between a filter and a value expression. Show both safe reductions and rejected counterexamples.

Extend the existing acceptance target. Import any new family tests from that target and send the coordinator the exact public integration points.

```sh
lake build SummonDB.Tests.Rules.Scalar.Acceptance
git diff --check -- SummonDB/Rules/Expression/ SummonDB/Rules/Predicate/ SummonDB/Rules/Projection/ SummonDB/Tests/Rules/Scalar/
```

Return proof names, test inputs, before and after measurements, dependency requests and inventory dispositions using [the evidence format](shared.md#reconcile-evidence).
