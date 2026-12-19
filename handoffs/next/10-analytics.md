# 10 — Aggregation, ordering and windows

Follow the [shared contract](shared.md) and reconcile [inventory section 10](../coverage.md#owner-10). Start independent audits now. Integration depends on 01 observations, 02 facts and 06 typed rules.

## Exclusive write scope

- `SummonDB/Rules/Aggregate/`
- `SummonDB/Rules/Window/`
- `SummonDB/Rules/Sort/`
- `SummonDB/Rules/SetOperation/`
- `SummonDB/Tests/Rules/Analytical/`

## Implementation sequence

1. Read Rules/Aggregate/Union and Sort/Limit. Reconcile aggregate functions and existing partition lemmas before introducing decompositions.
2. Implement guarded partial aggregation, grouping-key reductions and branch-local rewrites for set operations. Carry sum and count for AVG. Preserve empty-input behavior, DISTINCT and filters.
3. Add frame-safe window reuse, sort elimination and limit movement. Submit alternatives through 06 and provide 05 with the exact state requirements.

## Acceptance

Check unequal partitions, NULL-only groups, empty global aggregates, order ties, nonzero offsets, duplicate-sensitive set operations and two consumers requiring different orders.

Extend the existing acceptance target. Import any new family tests from that target and send the coordinator the exact public integration points.

```sh
lake build SummonDB.Tests.Rules.Analytical.Acceptance
git diff --check -- SummonDB/Rules/Aggregate/ SummonDB/Rules/Window/ SummonDB/Rules/Sort/ SummonDB/Rules/SetOperation/ SummonDB/Tests/Rules/Analytical/
```

Return proof names, test inputs, before and after measurements, dependency requests and inventory dispositions using [the evidence format](shared.md#reconcile-evidence).
