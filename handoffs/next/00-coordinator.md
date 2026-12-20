# 00 Integration and release

Apply [shared rules](shared.md). Own public imports, Optimizer modules, Rules/Schedule, Verification, top-level tests, architecture checks and build configuration. Integrate family fragments only after their writer exits. Give each worker one [assignment](README.md). Record HEAD, dirty paths, baseline failures and external reports. Preserve unrelated work. Run narrow builds first to distinguish dependency failures from regressions.

## Integration order

1. Check the 01 and 04 observations, reference translations and validity proofs, then 02 analysis refresh and 06 alternatives. Require `CertifiedPlan.check` and `Alternative.certify` to agree with full validation. Compare cached and rebuilt values after edits. Test an empty relation with a nonempty declared schema and a shared producer feeding order-sensitive and insensitive roots.
2. Review 03 and 05 against resource prices and 12 against physical eligibility and execution. Connect capabilities from 13 and 15 only with execution proofs. Wire choices inside Candidate.steps and Execution.runNode. Require price_correct, baseline compatibility and execute_correct for every policy. Test changed memory weights, ties, stale evidence and runtime caps.
3. For each of 08–11 and 14, import the proved family fragment into the existing family list once. Use the one standardRegistry. Register a matching changed-DAG witness in Tests/ArchitecturePipeline in the same change. Check disabled IDs, rule ordering, HEP termination, predicate pushdown and preservation of every output. Keep search independent of concrete rules.
4. Compare 07 with Verification.enumerate over the actual Candidate.steps. Check no roots, bad roots, repeated roots, width zero, pruning, interrupted searches and a losing early choice that later wins. Reprove reachability, baseline, complete optimality and lowerBound_sound for any changed space. Keep the request and result API unique.
5. Reconcile reports with all 509 IDs in [coverage](../coverage.md). Require actual product reachability and executable guards for integrated claims. Keep unsupported scopes explicit. Verify new modules are reachable, tests run by default and no duplicate proof or dispatch infrastructure was introduced.

## Release checks

```sh
lake build SummonDB.Tests.Architecture SummonDB.Tests.Public SummonDB.Tests.ArchitecturePipeline
lake build SummonDB.Tests.Coverage SummonDB.Tests.Outputs SummonDB.Tests.Execution
lake build
git diff --check
git status --short
```

Audit theorem axiom sets, record tested revision and uncommitted state, reproduced measurements, coverage counts and exact remaining failures. Repair integration in owned files. Never weaken a guard to land a rule. Leave commits to the parent coordinator.
