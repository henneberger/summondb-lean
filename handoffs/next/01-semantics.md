# 01 Observation laws and relational semantics

Own the full area under the [shared contract](shared.md), including [inventory 01](../coverage.md#owner-01) with cross-cutting laws supporting every topic. Use OrderContract, SchemaShapes and catalog 10-sort as starting points in the two reference repositories. Check their assumptions against local semantics.

## Authority and boundaries

- `SummonDB/IR/`
- `SummonDB/Semantics/`
- `SummonDB/Tests/Semantics/`

Design and implement across these directories. Split modules, remove duplication, strengthen proofs, tune execution and repair regressions as needed. Choose the order by impact and dependencies. The first deliverable sets direction and leaves the rest of the area in scope. Continue through the applicable inventory and additional gaps discovered locally. Keep interfaces compatible for parallel consumers and route cross-layer changes to [00](00-coordinator.md).

## Existing integration points

Start with Semantics/Observation, Refinement, Laws/Projection and DAG/Equivalence/Consumers. Keep operator laws below DAG. 04 owns lifting through references.

## Implementation and proof obligations

Prove compositional order and multiplicity laws for projections through ordered slices. Derive sufficient tie and offset conditions for preserving a window or top-k result. Exhibit a failed weakening.

Extend congruence and width results across joins, correlations, windows and sets. Include NULL padding and empty global aggregates. Supply 02, 06 and 09 the weakest useful premises for each law. Preserve the closed relational IR.

## Acceptance and measurement

Exhibit a permutation that changes LIMIT and a duplicate that changes COUNT. Prove exact equality on the safe fragment.

Count the operators with a usable law for each observation and show one downstream composition. Provide a reproducible fixture with expected behavior and rejected cases. Include new tests from your acceptance module. Test independently when another owner has a broken dependency. Check axioms and return the evidence rows required by [shared.md](shared.md).

```sh
lake build SummonDB.Tests.Semantics.Acceptance
git diff --check -- SummonDB/IR/ SummonDB/Semantics/ SummonDB/Tests/Semantics/
```
