# 04 Machine-checked catalog accounting

Read the [shared contract](shared.md). Own Verification/Coverage.lean, Verification/Coverage/, Tests/Coverage.lean and Tests/Coverage/. All [inventory](../coverage.md) IDs pass through this audit. Implementation ownership remains with the numbered lanes. Publish evidence constructors and reporting conventions early.

## Baseline

Compare IDs from the first TSV column with the existing parsed inventory. Require exactly 509 unique IDs and exact set equality. Run this external comparison at baseline and release. Keep normal Lean builds independent of external repositories. Reuse Verification.topics and the existing Evidence audit. Inspect the seven original scoped rows and any previous additions. Preserve the evidence while reassessing its scope.

## Implementation

- Represent one disposition per ID in Lean with owner, scope and a reason for every gap. Use the inventory as the sole ID source. Require totality, uniqueness, correct owner and disjoint status counts. Reject unknown or omitted IDs. Do not silently count missing reports as reviewed work.
- Split evidence by family under Tests/Coverage/. Aggregate once in Tests/Coverage.lean. Keep production imports clean. Retain checks on declaration existence and theorem kinds. For integrated claims require product-path and regression witnesses with checked types tied to the implementation. Use typed adapters for distinct claim families and executable fixtures for reachability. A valid name or an unrelated theorem alone must fail.
- Distinguish a proved helper from a rule offered through the standard schedule, an executable policy and a catalog-wide behavior. Require 00's review of semantic scope and a disabled or rejected case. Preserve partial credit separately without including it in integrated counts.
- Compute counts by owner and status from the checked data. Return baseline, additions, downgrades, exact integrated numerator over 509 and remaining blockers. Include unsupported topics in the denominator. Keep each gap actionable.

## Acceptance

Add failing-input tests for duplicate, missing, unknown and misowned IDs, nonexistent names, wrong theorem kinds, unrelated proofs, missing product paths, absent controls and misleading partial claims. Check that all categories sum to 509. Test a real positive witness for a logical rule and a physical execution choice. Run again after 00 releases the integrated fixtures.

```sh
lake build SummonDB.Tests.Coverage
```
