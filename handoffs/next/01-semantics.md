# 01 — Operator observations and schema laws

Follow the [shared contract](shared.md) and reconcile [inventory section 01](../coverage.md#owner-01). Start independent audits now. Integration depends on Phase 0.

## Exclusive write scope

- `SummonDB/IR/`
- `SummonDB/Semantics/`
- `SummonDB/Tests/Semantics/`

## Implementation sequence

1. Read IR/Relational and Semantics. Enumerate operators that inspect row order, multiplicity, NULL, frame boundaries or column position.
2. Prove reusable congruence and row-width laws for projections, joins, correlations, windows and set operations. Cover empty global aggregates and padded outer rows.
3. Expose the precise preconditions for weakening order to permutation and for strengthening a schema. Send 02, 06 and 09 usable transport lemmas.

## Acceptance

Exhibit a permutation that changes LIMIT and a duplicate that changes COUNT. Prove exact equality on the safe fragment.

Extend the existing acceptance target. Import any new family tests from that target and send the coordinator the exact public integration points.

```sh
lake build SummonDB.Tests.Semantics.Acceptance
git diff --check -- SummonDB/IR/ SummonDB/Semantics/ SummonDB/Tests/Semantics/
```

Return proof names, test inputs, before and after measurements, dependency requests and inventory dispositions using [the evidence format](shared.md#reconcile-evidence).
