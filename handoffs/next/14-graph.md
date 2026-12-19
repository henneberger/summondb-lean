# 14 — Relational graph specialization

Follow the [shared contract](shared.md) and reconcile [inventory section 14](../coverage.md#owner-14). Start independent audits now. Integration depends on 02 properties, 08 implications and 11 iteration laws.

## Exclusive write scope

- `SummonDB/Rules/Graph/`
- `SummonDB/Tests/Graph/`

## Implementation sequence

1. Read Rules/Graph/Reachability and its combined metadata cache. Identify graph topics expressible with relational recursion, filters, joins and aggregates.
2. Add guarded anchor pruning, infeasible transition elimination and bounded expansion reuse. Consume Property.prod and predicate remapping. Send missing generic facts to 02 or 08.
3. Submit legal recursive alternatives through 06 and communicate fan-out estimates to 03. Keep depth limits, seed inclusion and duplicate policies explicit.

## Acceptance

Test cycles, self loops, disconnected components, duplicate edges, zero depth, NULL keys and one seed shared across outputs. Compare each finite depth with direct evaluation.

Extend the existing acceptance target. Import any new family tests from that target and send the coordinator the exact public integration points.

```sh
lake build SummonDB.Tests.Graph.Acceptance
git diff --check -- SummonDB/Rules/Graph/ SummonDB/Tests/Graph/
```

Return proof names, test inputs, before and after measurements, dependency requests and inventory dispositions using [the evidence format](shared.md#reconcile-evidence).
