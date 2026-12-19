# 02 — Certified constraints and schema transport

Follow the [shared contract](shared.md) and reconcile [inventory section 02](../coverage.md#owner-02). Start independent audits now. Integration depends on Phase 0.

## Exclusive write scope

- `SummonDB/Metadata/`
- `SummonDB/Tests/Metadata/`

## Implementation sequence

1. Start from Metadata/Schema, Properties, Facts, Width and Empty. Inventory the facts already available for each operator.
2. Derive keys, non-null columns, equality classes and conditional dependencies in Property. Use prod to combine them with widths and refined bounds. Prove the projection laws for each consumer.
3. Give 06 an output schema lookup for empty replacements and 09 the evidence needed to reason about match multiplicity. Distinguish trusted constraints from facts inferred without assumptions.

## Acceptance

Cover nullable keys, conflicting constraints, missing sources, two consumers with different projections and an empty but typed relation. Compare combined and independent transfer counts.

Extend the existing acceptance target. Import any new family tests from that target and send the coordinator the exact public integration points.

```sh
lake build SummonDB.Tests.Metadata.Acceptance
git diff --check -- SummonDB/Metadata/ SummonDB/Tests/Metadata/
```

Return proof names, test inputs, before and after measurements, dependency requests and inventory dispositions using [the evidence format](shared.md#reconcile-evidence).
