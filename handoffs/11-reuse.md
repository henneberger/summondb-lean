# 11 — Decorrelation, recursion and shared computation

Own relational alternatives for correlated execution, fixed-point computation and shared producer placement.

Read [shared instructions](shared.md) before editing. Work on main in the shared checkout. Start after the [wave 3 release](README.md#queue).

## Ownership

- `SummonDB/Rules/Decorrelation/`
- `SummonDB/Rules/Recursion/`
- `SummonDB/Rules/Materialization/`
- `SummonDB/Tests/Rules/Reuse/`

Read Rules/Materialization/Share.lean, DAG/Replacement.lean and Semantics/Joins.lean. Compare Decorrelate, CountDecorrelate, MagicSets, RecPushdown, MaterializationSearch and Materialize/FlinkDag in the reference checkouts.

Use 04’s shared graph identity and replacement services. Consume 09’s join legality and 10’s aggregate laws. Supply relational recursion to 14 and reusable producer contracts to 15. Send placement choices to 07.

## Implementation sequence

1. Track correlated bindings and derive scalar, lateral, EXISTS, NOT EXISTS, IN and NOT IN alternatives. Preserve empty scalar results, multirow errors, per-binding fetch and SQL NULL behavior.
2. Implement view and CTE inlining, shared scans, projection union, disjunctive filters with per-consumer residuals, common aggregate state, reusable subplans, partial materialization and view substitution.
3. Generate both shared and duplicated producer alternatives when lawful. Capture cache validity, snapshot identity, parameters, refresh and lifetime obligations. Respect consumers outside the changed region.
4. Implement semi-naive recursion, seed restriction, magic sets, invariant extraction, key-based state and safe duplicate reduction. Keep the representation acyclic using the released iterative semantics.

## Proof and regression gates

Prove correlation capture avoidance, consumer-specific residual equivalence and materialization freshness assumptions. Establish recursion equivalence by induction on iterations or a proved fixed-point theorem. Keep bounded and unbounded claims distinct.

Test nullable NOT IN, empty correlated count, duplicate outer rows, mixed filtered and unfiltered readers, stale cached results, parameter changes, cycles, repeated paths, zero iterations and a lower-cost recomputation alternative.

## Build and return

Build the specific modules you change. Create the test module below in your owned test directory.

```sh
lake build SummonDB.Rules.Materialization.Share
lake build SummonDB.Tests.Rules.Reuse.Acceptance
```

Return the [evidence report](shared.md#return-to-the-coordinator) for [your scope](coverage.md#owner-11). Include the exported interface other workers can consume and every outstanding obligation.
