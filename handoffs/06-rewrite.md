# 06 — Rewrite infrastructure and HEP

Own the machinery that executes verified transformations across operator families and search strategies.

Read [shared instructions](shared.md) before editing. Work on main in the shared checkout. Start after the [wave 2 release](README.md#queue).

## Ownership

- `SummonDB/Rewrite/`
- `SummonDB/Tests/Rewrite/`

Start with Rewrite/{Local,Pass,Expansion,Pattern,Composition,Scheduling,Walk,Scalar,Aggregates}.lean. Inspect DAG.Replacement and the schedule assembled by the coordinator.

Use 04’s graph services, 01’s observation contracts and 02’s certified facts. Provide rule interfaces to 08–15 and a common transition interface to 07. Leave concrete rules and default schedules with their owners.

## Implementation sequence

1. Generalize the current matching and binding infrastructure with typed operands, explicit evidence, root indexing and deterministic rule IDs. Keep existing Local, Scalar and Expansion rules usable through the same verified steps.
2. Add ordered groups, traversal directions, worklists, fixed points, priorities, match budgets and iteration bounds. Define a reproducible tie policy. Keep deterministic execution and candidate generation on the same transformations.
3. Use consumer indexes for incremental rematching, invalidate stale bindings and detect repeated states with equality confirmation. Account for rules that introduce multiple new nodes or remove the current root.
4. Return traces with node identities, rule ID, applicable evidence, change and termination reason. Make the trace replayable against checked transitions. Give search a way to request local alternatives without duplicating rule code.

## Proof and regression gates

Prove soundness, validity and termination of composed scheduling under each stopping policy. Distinguish a fixed point from budget exhaustion. Prove worklist completeness under clear dependency assumptions or conservatively rescan.

Test identity passes, oscillating rewrites, zero budgets, changed producer fan-out, invalid replacements, many rules sharing a pattern and order-sensitive windows. Compare incremental scheduling with deterministic rescanning on small DAGs.

## Build and return

Create the test module below in your owned test directory.

```sh
lake build SummonRewrite
lake build SummonDB.Tests.Rewrite.Acceptance
```

Return the [evidence report](shared.md#return-to-the-coordinator) for [your scope](coverage.md#owner-06). Include the exported interface other workers can consume and every outstanding obligation.
