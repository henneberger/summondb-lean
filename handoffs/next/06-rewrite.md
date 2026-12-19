# 06 — Typed rewrites and HEP scheduling

Follow the [shared contract](shared.md) and reconcile [inventory section 06](../coverage.md#owner-06). Start independent audits now. Integration depends on 01 observation laws, 02 schemas and 04 mapping.

## Exclusive write scope

- `SummonDB/Rewrite/`
- `SummonDB/Tests/Rewrite/`

## Implementation sequence

1. Read Rewrite/Pass, Expansion, Schema, FixedPoint and Scheduling. Trace why an empty replacement can erase the declared output type.
2. Provide schema-aware empty construction and preservation lemmas for all mapped outputs, including interior consumers. Expose one certified replacement interface for rules with multiple alternatives.
3. Add dependency-directed reapplication and work budgets to the existing HEP engine. Preserve the schedule semantics or explicitly prove the new policy. Coordinate counters and candidates with 07.

## Acceptance

Check false filters and UNKNOWN joins over typed inputs, grouped passes, a two-cycle, exhausted fuel, invalid replacements and a shared consumer. Prove a fixed-point report implies a stable round.

Extend the existing acceptance target. Import any new family tests from that target and send the coordinator the exact public integration points.

```sh
lake build SummonDB.Tests.Rewrite.Acceptance
git diff --check -- SummonDB/Rewrite/ SummonDB/Tests/Rewrite/
```

Return proof names, test inputs, before and after measurements, dependency requests and inventory dispositions using [the evidence format](shared.md#reconcile-evidence).
