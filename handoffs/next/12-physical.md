# 12 — Physical alternatives and access selection

Follow the [shared contract](shared.md) and reconcile [inventory section 12](../coverage.md#owner-12). Start independent audits now. Integration depends on 05 resources, 06 contracts and 07 submission.

## Exclusive write scope

- `SummonDB/Physical/`
- `SummonDB/Rules/Physical/`
- `SummonDB/Rules/Access/`
- `SummonDB/Tests/Physical/`

## Implementation sequence

1. Inspect Physical/Join and Optimizer/Execution. Trace capabilities, index evidence and prices from the optimizer into the selected algorithm.
2. Expose legal physical candidates before logical selection using a coordinator-owned bridge. Add ordered access, join and aggregation refinements using common resource constructors. Preserve a verified fallback.
3. Prove each implementation refines execution and selection minimizes price over eligible alternatives. Give 13 exact residual and index contracts. Route execution through the existing dispatcher.

## Acceptance

Test missing or mismatched indexes, repeated keys, NULLs, residual predicates, low build caps and nonlegacy price reversals. Show order equality and measure build and probe work separately.

Extend the existing acceptance target. Import any new family tests from that target and send the coordinator the exact public integration points.

```sh
lake build SummonDB.Tests.Physical.Acceptance
git diff --check -- SummonDB/Physical/ SummonDB/Rules/Physical/ SummonDB/Rules/Access/ SummonDB/Tests/Physical/
```

Return proof names, test inputs, before and after measurements, dependency requests and inventory dispositions using [the evidence format](shared.md#reconcile-evidence).
