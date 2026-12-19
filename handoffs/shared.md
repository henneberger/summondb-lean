# Instructions for every implementer

Read [the dispatch index](README.md) and your numbered assignment. Work on the shared checkout. Keep these files read-only during implementation.

## Before editing

Run from the repository root.

```sh
cd /Users/henneberger/summondb-lean
git rev-parse --show-toplevel
git branch --show-current
git status --short
cat lean-toolchain
cat lakefile.toml
cat SummonDB/Tests/Architecture.lean
```

Confirm the checkout is on main. If it differs, report the mismatch without switching branches. Record pre-existing changes in your owned files and preserve them. Staged and untracked files may belong to others. Check the coordinator’s Phase 0 release and your brief’s prerequisites. Start with an independent slice if another interface is still pending.

## Working together

- Work directly on main. Never create a branch or worktree, reset, stash, clean, stage, commit, push or edit shared Git configuration. Leave integration commits to the coordinator when authorized.
- Only edit the paths assigned in your brief. Tests live in your own directory. A path ending in a slash includes its descendants. Read other modules freely. Shared entry points, manifests, CI, schedules and cross-family tests belong to [the coordinator](00-coordinator.md).
- Request a shared change with the exact Lean signature, law, caller, expected import direction and smallest failing example. Continue independent work while waiting. Avoid private copies of missing types, rules, functions or traversals.
- Build narrow targets. Keep the common Lake cache intact. If a concurrent edit breaks a dependency, record the first failing module, notify its owner through the coordinator and retry after integration. Never repair an unrelated file.
- Keep work in compiling increments. Report each substantial milestone, interface conflict or discovered counterexample. Continue through the full backlog, including proofs, adversarial cases and integration fixes. Do not start additional agents or generate project documentation.

## Product contracts

Use one relational DAG and the existing Lean primitives. No SQL AST, alternate tree evaluator, tree optimizer, extensible function catalog, parallel cost model or second search engine. Use only Calcite relational operators. Express algorithm choices through physical alternatives. Require coordinator review before changing the closed IR. Preserve input occurrence identity, output column order, duplicate counts, NULL behavior and all consumers of a shared producer.

The existing pass contract requires exact evaluation equality for every database. A rule needing integrity constraints, a weaker observation or physical assumptions must use the corresponding released proof contract. Retain the original plan when a premise cannot be established. Keep checked schema validation, graph validity and result preservation separate. Never use estimates, samples, hints or passing examples as semantic premises.

Use Lean and mathlib. No sorry, admit, custom axioms, unsafe implementations, unproved rewrite bypasses or vacuous premises. Check important proof dependencies with #print axioms in a temporary Lean file outside the checkout. Keep tests executable with #guard and theorem examples. Include positive, negative and shared-consumer cases. Measure optimizer work separately from modeled execution cost.

## References and coverage

Use the following local sources for scope and counterexamples. Re-derive each transformation using SummonDB semantics.

- /Users/henneberger/orchiddb/cypher-lean/CypherLean/IR/catalog.tsv
- /Users/henneberger/orchiddb/cypher-lean/CypherLean/Optimize/
- /Users/henneberger/orchiddb/cypher-lean-opt-catalog/docs/optimization-catalog/content/catalog/
- /Users/henneberger/orchiddb/cypher-lean-opt-catalog/CypherLean/Optimize/

Find your IDs in [coverage.md](coverage.md). Search the TSV by exact first field. Read the matching topic, inspect both implementations where available and test assumptions independently. One implementation may support several IDs. Each ID still requires its own applicability and evidence. For a topic spanning families, the named owner collects evidence and requests contributions from the relevant file owner.

## Return to the coordinator

Send a concise report through your existing agent channel. Include these fields for each completed slice.

```text
Subsystem and milestone
Files changed and pre-existing edits preserved
Exported Lean declarations and integration hook
Topic ID | disposition | implementation | proof | integration site | test | assumptions or blocker
Commands run and outcomes
Counterexamples and measurements
Remaining work and requested interfaces
```

Use fully qualified declarations. Include exact paths for regression tests and exact inputs for reproducing failures. Separate proven facts from experimental performance. A worker can report a candidate as ready for integration. Only the coordinator records integrated coverage after the product build and end-to-end test pass.
