# 09 Join reduction and order enumeration

Follow the [shared contract](shared.md) and own all 26 [assigned topics](../coverage.md#owner-09). Reconcile existing evidence with 04. Continue through all applicable items after the first milestone.

## Write scope

- Rules/Join/
- Rules/JoinOrder/
- Tests/Rules/Join/

## First milestone

Check CandidateRegistry, OuterToInner, Transitive and UniqueElim against real match guards. Prove each elimination preserves multiplicity and projected column positions. Capture the missing-match and duplicate-key counterexamples.

## Implementation and proof obligations

Implement cross-to-inner conversion, empty propagation, outer reduction, guarded key elimination and semi-join simplification. Expand JoinOrder/Enumeration over shared DAG inputs with column remapping and explicit legality constraints. Distinguish bag equivalence from ordered output. Require proved restoration or a certified consumer observation before changing visible order.

## Interfaces

Use 02 key and match facts and 08 implication lemmas. Feed finite alternatives to 07 through 06. Keep one search engine. 12 selects physical join implementations. Supply 00 reachable examples for each family.

## Acceptance and measurement

Test NULL keys, false versus unknown ON conditions, repeated matches, LIMIT above a join, a shared ordered root and a bushy plan. Record legal orders, rejected orders, candidate counts and prices.

```sh
lake build SummonDB.Tests.Rules.Join.Acceptance
```
