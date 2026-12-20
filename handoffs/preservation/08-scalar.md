# 08 Expressions, predicates and projections

Follow the [shared contract](shared.md) and own all 54 [assigned topics](../coverage.md#owner-08). Reconcile existing evidence with 04. Continue through all applicable items after the first milestone.

## Write scope

- Rules/Expression/
- Rules/Predicate/
- Rules/Projection/
- Tests/Rules/Scalar/

## First milestone

Trace Folding, Normalize, Predicate/Implication, Range, Remap and Projection/Compose through the registry. Consolidate repeated boolean and substitution laws. Prove value equality separately from filter acceptance under three-valued logic.

## Implementation and proof obligations

Extend constant folding, contradiction detection, redundant predicates, range merging and transitive consequences. Implement projection pruning and composition with index remapping. Derive guarded predicate moves across projections, joins, sets, aggregates and partition keys. Preserve consumer-specific filters on shared inputs. Classify catalog operations missing a function or semantic premise explicitly.

## Interfaces

Publish generic predicate lemmas for 09 and 14. 09 owns join shape changes, 10 owns analytic shape changes and 12 owns scan capabilities. Give 00 one registry fragment with disabled controls.

## Acceptance and measurement

Check UNKNOWN under NOT, nullable equality, reordered columns, conflicting intervals, duplicate projections, outer padding and a window filter that changes rank. Measure predicate evaluations and projected width.

```sh
lake build SummonDB.Tests.Rules.Scalar.Acceptance
```
