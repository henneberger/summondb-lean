# 12 Physical implementations and access policy

Own the full area under the [shared contract](shared.md), including [inventory 12](../coverage.md#owner-12) with 78 assigned topics. Use InterestingOrders, LateMaterialize and catalogs 08-phys and 13-access as starting points in the two reference repositories. Check their assumptions against local semantics.

## Authority and boundaries

- `SummonDB/Physical/`
- `SummonDB/Rules/Physical/`
- `SummonDB/Rules/Access/`
- `SummonDB/Tests/Physical/`

Design and implement across these directories. Split modules, remove duplication, strengthen proofs, tune execution and repair regressions as needed. Choose the order by impact and dependencies. The first deliverable sets direction and leaves the rest of the area in scope. Continue through the applicable inventory and additional gaps discovered locally. Keep interfaces compatible for parallel consumers and route cross-layer changes to [00](00-coordinator.md).

## Existing integration points

Start with Physical/Planning and Join. Read Optimizer/Pipeline/Candidate and Execution/Run as clients. Policy already distinguishes hash joins with a verified logical fallback.

## Implementation and proof obligations

Extend a concrete eligible implementation or index reuse case. Prove ordered results including duplicates, NULLs and residuals. Reconcile the resource charge with what is known at planning time and preserve a verified fallback.

Develop ordered access, join and aggregation choices through Policy, Estimates and extend. Supply 00 with updated eligibility, depth, memo identity, price and dispatcher obligations. Coordinate scan capabilities with 13. Keep physical execution code under Physical and logical rule proofs within allowed imports.

## Acceptance and measurement

Test missing or mismatched indexes, repeated keys, NULLs, residual predicates, low build caps and nonlegacy price reversals. Show order equality and measure build and probe work separately.

Separate build, probe, index reuse, cap fallback and execution work from estimated price. Provide a reproducible fixture with expected behavior and rejected cases. Include new tests from your acceptance module. Test independently when another owner has a broken dependency. Check axioms and return the evidence rows required by [shared.md](shared.md).

```sh
lake build SummonDB.Tests.Physical.Acceptance
git diff --check -- SummonDB/Physical/ SummonDB/Rules/Physical/ SummonDB/Rules/Access/ SummonDB/Tests/Physical/
```
