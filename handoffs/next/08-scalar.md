# 08 Scalar expressions, predicates and projections

Own the full area under the [shared contract](shared.md), including [inventory 08](../coverage.md#owner-08) with 54 assigned topics. Use BoolNullSimplify, ConstProp, ColumnPrune and catalog 01-expr through 03-proj as starting points in the two reference repositories. Check their assumptions against local semantics.

## Authority and boundaries

- `SummonDB/Rules/Expression/`
- `SummonDB/Rules/Predicate/`
- `SummonDB/Rules/Projection/`
- `SummonDB/Tests/Rules/Scalar/`

Design and implement across these directories. Split modules, remove duplication, strengthen proofs, tune execution and repair regressions as needed. Choose the order by impact and dependencies. The first deliverable sets direction and leaves the rest of the area in scope. Continue through the applicable inventory and additional gaps discovered locally. Keep interfaces compatible for parallel consumers and route cross-layer changes to [00](00-coordinator.md).

## Existing integration points

Start with Rewrite/Traversal/Walk, Scalar, Rules/Predicate/Registry, Predicate/TypedEmpty and Metadata/Lineage/Projection. Respect existing normalization and pushdown.

## Implementation and proof obligations

Implement projection composition using certified lineage and a growth guard. Prove substitution for values and accepted predicates, including repeated and reordered columns. Offer a changed shared-DAG candidate through Rule.offer.

Extend contradictions, range intersections, equality chains and NULL-sensitive implications. Consolidate generic laws in Predicate for 09 and 14. Distinguish Scalar.visit from Scalar.condition and preserve three-valued results. Test idempotence and growth limits.

## Acceptance and measurement

Exercise NOT UNKNOWN, nullable self equality, conflicting ranges, noninjective projections and conditions shared between a filter and a value expression. Show both safe reductions and rejected counterexamples.

Report expression sizes, repeated visits and accepted versus rejected rule opportunities. Provide a reproducible fixture with expected behavior and rejected cases. Include new tests from your acceptance module. Test independently when another owner has a broken dependency. Check axioms and return the evidence rows required by [shared.md](shared.md).

```sh
lake build SummonDB.Tests.Rules.Scalar.Acceptance
git diff --check -- SummonDB/Rules/Expression/ SummonDB/Rules/Predicate/ SummonDB/Rules/Projection/ SummonDB/Tests/Rules/Scalar/
```
