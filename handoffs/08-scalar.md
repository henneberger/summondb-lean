# 08 — Expression, predicate and projection optimization

Own simplification and predicate placement through the existing scalar traversal and verified rule interfaces.

Read [shared instructions](shared.md) before editing. Work on main in the shared checkout. Start after the [wave 2 release](README.md#queue).

## Ownership

- `SummonDB/Rules/Expression/`
- `SummonDB/Rules/Predicate/`
- `SummonDB/Rules/Projection/`
- `SummonDB/Tests/Rules/Scalar/`

Read Rules/Expression/{Folding,Simplify}.lean, Rules/Predicate/ and Rules/Projection/PushDown.lean. Compare ConstProp, BoolNullSimplify, PredicateLattice, ExprSimplify and ProjPushPrune.

Consume 01’s scalar laws, 02’s certified domains and 06’s traversal. Collect predicate-movement evidence from the owners of Join, Aggregate, Window, SetOperation, Materialization and Access. Keep their files untouched. Give 09 the reusable equality and implication interface.

## Implementation sequence

1. Audit current reductions. Extend constant folding, arithmetic, CASE, casts, COALESCE, NULL handling, Boolean normalization, common expressions and safe predicate inversion. Request missing primitive semantics from 01.
2. Implement equality classes, constant and range propagation, contradiction detection, implication and redundant conjunct removal. Distinguish equivalence in filters from truth-value equivalence in projected expressions.
3. Implement predicate factoring, safe expansion, ordering, pullup and pushdown across applicable consumers. Respect volatility, errors, security barriers and outer-join null extension. Bound expansion explicitly.
4. Merge projections, remap columns, prune unneeded expressions and defer expensive evaluation. Union demand across all readers before changing a producer. Offer alternative placements to search through the shared interface.

## Proof and regression gates

Prove substitutions and remappings preserve output order and values. Prove conditional rules from certified premises. Show each rewrite preserves SQL unknown wherever the consumer can observe it.

Test NULL multiplied by zero, NULL self-equality, contradictory equality chains, incomparable types, lossy casts, guarded errors and disjoint column demand from two consumers. Measure rule applications on large expression batches and check HEP and search use identical rules.

## Build and return

Build the specific modules you change. Create the test module below in your owned test directory.

```sh
lake build SummonDB.Rules.Expression.Simplify SummonDB.Rules.Predicate.PushDown
lake build SummonDB.Tests.Rules.Scalar.Acceptance
```

Return the [evidence report](shared.md#return-to-the-coordinator) for [your scope](coverage.md#owner-08). Include the exported interface other workers can consume and every outstanding obligation.
