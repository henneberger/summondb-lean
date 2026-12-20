# 00 Integration and release

Read the [shared contract](shared.md). Own SummonDB.lean at repository root, Optimizer.lean, Optimizer/, Rules/Schedule.lean, top-level Tests files except Coverage.lean, build configuration and central architecture guards. Coordinate IR, DAG and shared semantic changes only when needed. Reserve all other paths for their assigned writers. Only 04 edits the coverage audit.

## Baseline and first gate

Verify the prior dispatchers and integration writer have exited. Inspect logs for denied writes, compare reports against the working tree and record HEAD, staged, unstaged and untracked files. Build the release targets below. Publish failures by origin and assign each to one writer. Confirm the exact inventory with 04. Resolve concurrent changes before releasing shared signatures.

Wire 01's validation proofs and 06's CertifiedPlan theorem into OptimizationResult.execute_typed. Derive output conformance for every backend from execute_correct, input certification and the request's source premise. Verify the proof applies to bounded and exact strategies, including empty outputs. Add public signature checks and a negative example showing why the DB premise matters. Keep execute_correct unconditional. Ensure the architecture audit reaches every new production theorem.

## Product integration

1. Compare refreshed and rebuilt analysis after shared edits. Check 02's cache bridge and 03's inputs against 05's resource price. Verify that an estimate can alter selection without changing legality.
2. Enable each family fragment once in standardRegistry. For each enabled alternative add a changed-DAG witness to ArchitecturePipeline and a disabled or failing guard. Check HEP stability, priority, overlapping matches and every root. Preserve the baseline choice.
3. Connect 12's policy choices and verified 13 and 15 capabilities in Candidate.steps and Execution.runNode. Require price agreement, fallback and ordered execution proofs. Test stale evidence and two weight settings that change the selected plan.
4. Compare 07's exact results with independent small enumeration over actual steps. Exercise repeated roots, zero budget, pruning and a locally expensive choice that later wins. Check HEP and DP share rule definitions.
5. Give 04 reviewed declarations and product fixtures. Reconcile all IDs including partial and unsupported items. Review each claimed implication and check that the named test invokes the production behavior. Publish counts and changes from baseline with outstanding failures.

## Release commands

```sh
lake build SummonDB.Tests.Architecture SummonDB.Tests.Public SummonDB.Tests.ArchitecturePipeline
lake build SummonDB.Tests.Coverage SummonDB.Tests.Outputs SummonDB.Tests.Execution
lake build
git diff --check
git diff --cached --check
git status --short
```

Record the exact checkout and all failed commands. Keep the release open for unresolved type preservation, missing inventory rows, invalid proof dependencies or untested registrations. Leave commits to the parent.
