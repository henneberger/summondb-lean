# Shared contract for the next wave

Read [dispatch](README.md), your numbered brief and your linked inventory section. The previous briefs are historical background. Use the current code and these assignments for ownership.

## Start on main

```sh
cd /Users/henneberger/summondb-lean
git rev-parse --show-toplevel
git branch --show-current
git status --short
cat lean-toolchain lakefile.toml SummonDB/Tests/Architecture.lean
```

Use the one shared checkout on main. Report a mismatch without switching branches. Preserve all pre-existing work. No worktrees, branches, resets, stashes, cleaning, shared cache removal, staging, commits or pushes by workers. The coordinator may commit reviewed paths on main. Do not spawn more agents. Keep the handoffs read-only.

Own your full sequence through integration and counterexample repair. Edit only assigned directories, including tests. Request changes elsewhere with a signature, import direction, consumer, required law and minimal failing input. Continue independent items while waiting. Build narrow targets and share blockers promptly. Recheck against the latest main before returning.

## Enforce the product contracts

- Use `DAG.MultiRoot` as the plan in HEP, DP, checked search, reports and execution. `Graph` stores relative-offset instructions. Keep ordered, repeated and empty outputs. Preserve unaffected consumers when specializing a shared producer. Compose through `Pass.run` and `Pass.preserves`, then `MultiRoot.step`.
- Preserve exact ordered tables for every DB in an unconditional pass. Separate schema, graph validity and value proofs. Use explicit checked evidence for constraints. Missing evidence retains the legal fallback. Never rely on estimated rows, observed samples or a cost decrease for correctness.
- Use `Scalar.visit` for three-valued equality and `Scalar.condition` for acceptance. Share general reasoning through Rules/Predicate. Combine certified metadata with `Property.prod` and `Property.read_prod`. Keep statistics distinct from certified bounds.
- Use `Optimizer.objective`, `ResourceVector` and `ResourceWeights.price`. Respect layer imports even when the coordinator must supply the objective as a parameter. HEP and both DP modes consume the same transformations. Exactness currently covers scheduled subsequences. Prove every enlargement of that space.
- Use Lean and mathlib. No sorry, admit, custom axioms, unsafe shortcuts, alternate evaluators, function catalogs, syntax trees or second optimization pipelines. Propose any closed IR change to the coordinator first. Restrict logical nodes to Calcite relational operators.
- Check theorem dependencies via temporary `#print axioms` commands outside the checkout. Add executable guards and general theorem examples. Exercise successful rewrites, failed premises, NULL, duplicates, empty input, shared diamonds and repeated roots. For cost changes record measured search work separately from modeled execution resources.

## Reconcile evidence

Use [the existing 509-topic inventory](../coverage.md) once. Match exact IDs against `/Users/henneberger/orchiddb/cypher-lean/CypherLean/IR/catalog.tsv`. Inspect both repositories under `/Users/henneberger/orchiddb/`, including `cypher-lean-opt-catalog/docs/optimization-catalog/content/catalog/` and each `CypherLean/Optimize/`. Use these to find cases and counterexamples. Derive implementations from SummonDB primitives.

Start with a gap audit, then implement each missing applicable slice in priority order. Reuse existing proofs before adding declarations. Return a row per assigned ID, even for unsupported semantics. Give the exact limitation and smallest missing premise. Only the coordinator marks integration after end-to-end checks.

```text
ID | scope | status | implementation | theorem | product caller | regression | assumptions or blocker
```

Return files changed, interfaces consumed and requested, build commands and outcomes, axiom checks, reproduced counterexamples, measurements and remaining gaps. Use fully qualified Lean names. Report milestones through the existing agent channel and continue without waiting for routine approvals.
