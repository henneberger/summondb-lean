# 09 — Join reductions and ordering

Follow the [shared contract](shared.md) and reconcile [inventory section 09](../coverage.md#owner-09). Start independent audits now. Integration depends on 01 order laws, 02 keys, 06 candidates and 08 remapping.

## Exclusive write scope

- `SummonDB/Rules/Join/`
- `SummonDB/Rules/JoinOrder/`
- `SummonDB/Tests/Rules/Join/`

## Implementation sequence

1. Audit Join/Reduce against inner, semi, anti and outer semantics. Identify exactly when row order and column order would change.
2. Implement guarded null rejection, unique-side elimination, transitive pushdown and typed empty results using shared metadata. Retain unmatched rows and duplicate counts where required.
3. Generate legal join-order alternatives through 07. Supply column restoration and order proofs or restrict the context. Leave physical algorithm selection to 12.

## Acceptance

Test NULL keys, many-to-many duplicates, padded outer output, self joins with distinct occurrences, a later LIMIT and shared build sides. Compare small alternative sets with 00.

Extend the existing acceptance target. Import any new family tests from that target and send the coordinator the exact public integration points.

```sh
lake build SummonDB.Tests.Rules.Join.Acceptance
git diff --check -- SummonDB/Rules/Join/ SummonDB/Rules/JoinOrder/ SummonDB/Tests/Rules/Join/
```

Return proof names, test inputs, before and after measurements, dependency requests and inventory dispositions using [the evidence format](shared.md#reconcile-evidence).
