# 00 — Integration and release

Use the [shared contract](shared.md). Own public imports, build files, CI, `SummonDB/Optimizer.lean`, `SummonDB/Optimizer/`, `SummonDB/Rules/Schedule.lean`, `SummonDB/Verification/` and top-level test files. All numbered worker directories are exclusive. Coordinate changes inside them with their owner. Commit only reviewed paths on main.

## Before dispatch

1. Record HEAD, status, toolchain, `lake build` result and the existing evidence in `Tests/Coverage.lean`. Preserve unrelated edits. Check each directory and target in the [queue](README.md).
2. Freeze `Pass.run`, `Pass.preserves`, `MultiRoot.step`, `MultiRoot.validate`, `Property.prod`, `Scalar.condition`, `Optimizer.objective`, `checkedReport` and `Optimizer.execute`. Publish names, laws and a compiling shared-diamond fixture with distinct schemas and repeated roots.
3. Release owners 01–04. Agree with 06 and 07 on one finite alternative interface. Require an explicit input candidate and a proof connecting each alternative to the same ordered outputs. Keep concrete rules out of Search. Release dependent briefs as soon as their required signatures and examples build.

## Integration sequence

- Wire certified schemas into replacement construction. Test a false filter and an UNKNOWN inner join with nonempty output schemas. Keep the existing checked fallback when a proof is missing. Check a second consumer still observes the original input.
- Connect source distributions, conditional selectivity and physical alternatives to the common resource price. Test a price change that reverses a plan choice, a tied choice and a rejected capability. Keep modeled optimality separate from measured runtime.
- Integrate rule families individually, then together through one schedule. Compare exact DP with the independent enumeration in Verification on small plans. Require complete bounded reports to match exact cost. Test width zero, cancellation, no outputs, repeated outputs, malformed roots and a losing early choice that later wins.
- Audit the existing inventory against the reference TSV by exact ID. Check that each owner returned its rows, reject duplicate evidence and record missing proofs or unsupported semantics. Each integrated row must name a reachable product caller and executable regression. Keep partial scopes explicit.

## Release gate

Run `lake build`, `lake build SummonDB.Tests.Architecture SummonDB.Tests.Public SummonDB.Tests.Coverage SummonDB.Tests.Outputs SummonDB.Tests.Execution`, `git diff --check` and `git status --short`. Inspect actual theorem dependencies and imports. Reproduce reported improvements on fixed inputs. Record resource prices, eligible choices, visited states and cache counts. Return the commit list, passing checks, quantified coverage and remaining counterexamples. Do not claim global optimality beyond the proved candidate space.
