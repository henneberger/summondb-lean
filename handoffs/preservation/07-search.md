# 07 Memoized exact and bounded search

Follow the [shared contract](shared.md) and own all 2 [assigned topics](../coverage.md#owner-07). Reconcile existing evidence with 04. Continue through all applicable items after the first milestone.

## Write scope

- Search/
- Tests/Search/

## First milestone

Audit Exploration/Kernel, Exploration/Budget, Memo/Key and Certificate/Metrics against DP.Reaches. Show key equality preserves future choices and price under a fixed request, remaining schedule and policy.

## Implementation and proof obligations

Prove optimality over finite reachable states, safe dominance and lower-bound pruning. Keep the incumbent reachable on interruption. Account for generated, merged, pruned and pending states including the unexpanded frontier. Prove budget accounting and certificate bounds under ties, empty choices and zero budget. Avoid rebuilding shared states.

## Interfaces

Use the 05 price laws and 06 offers. Give 00 small counterexample inputs and expected results for independent enumeration. 09 supplies join orders. Keep concrete rules and test oracles out of Search.

## Acceptance and measurement

Compare exact and bounded runs on a diamond, distinct physical policies for one DAG, and a high initial price followed by a cheaper completion. Record memo hits, expansions, frontier bound and achieved price at successive budgets.

```sh
lake build SummonDB.Tests.Search.Acceptance
```
