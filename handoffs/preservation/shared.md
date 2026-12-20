# Shared implementation contract

Read [dispatch](README.md), your brief and your [inventory section](../coverage.md). Work on main in the shared checkout. Before editing, record the following output.

```sh
pwd
git branch --show-current
git rev-parse HEAD
git status --short
cat lean-toolchain lakefile.toml SummonDB/Tests/Architecture.lean
```

Stop writes on a branch mismatch or a live collision. Continue independent work within your boundaries. Preserve staged, unstaged and untracked changes. Do not create worktrees, stage, commit, reset, stash, clean, push, change toolchains or delegate. Edit only your assigned Lean files and the designated external report. Leave both references and handoffs untouched. Only 00 coordinates exceptions and shared imports. All paths in briefs are relative to SummonDB unless explicitly rooted elsewhere.

## Scope and evidence

Compare each topic in ~/orchiddb/cypher-lean/CypherLean/IR/catalog.tsv with ~/orchiddb/cypher-lean-opt-catalog/docs/optimization-catalog/content/catalog/ and the CypherLean/Optimize modules in both projects. Record the reference behavior and a missing-premise counterexample. The prior implementation contains known mistakes. Reconstruct the behavior with local relational primitives and closed functions. Route requests for missing Calcite-style semantics to 00.

Audit existing code and tests first. Fix unfinished work before introducing another abstraction. Each brief's first milestone is a starting point. Continue across its full inventory, grouping topics by shared proof obligations. Add focused modules, improve algorithms and remove duplication within your scope. If an item requires unsupported semantics, identify the precise missing operation, give a minimal example and move to the next item. Do not implement a placeholder to increase coverage.

## Invariants

- Keep Optimizer.optimize as the sole optimization API. Optimize one DAG.MultiRoot with relative references, repeated roots, shared producers and stable output order. Never run independent optimizations per root.
- Use CertifiedPlan, Analysis, Property.correct and existing refresh laws. Keep source assumptions explicit. Validation implies row conformance only for conforming databases. A conditional typing theorem cannot discharge an unconditional rewrite obligation. Require evidence carried by the actual caller for every additional premise.
- Use Alternative.propose, certify and thenDo, DAG.Refines and RefinesOutputs. Preserve schemas and every ordered output. Transfer weaker intermediate facts through a proved consumer law. Preserve candidates on failed guards. Use one registry, traversal and HEP schedule. Export family fragments for 00 to wire once.
- Keep Candidate.steps, DP.choose, policy-aware memo identity and ResourceWeights.price. Exact guarantees range over the finite scheduled candidate space. Preserve a legal bounded result and a sound lower bound. Execution uses the selected policy and proved fallback. Keep measured performance separate from modeled costs.
- Respect Tests/Architecture.lean. Rules cannot import Physical, Storage, Stream or Optimizer. Production cannot depend on Verification or Tests. Use Lean and mathlib without sorry, admit, extra axioms, unsafe shortcuts or weakened guards. Check theorem dependencies with #print axioms. Only propext, Classical.choice and Quot.sound are allowed.

## Completion protocol

Publish stable signatures, paths and targeted build results as soon as another lane needs them. Include tests in your assigned acceptance module. Exercise positive and rejected cases, a shared diamond, repeated and empty roots, NULLs and duplicates wherever applicable. Show the actual change, ordered output equality and schema preservation. Supply 00 a request, settings, expected candidate or execution path and disabled control. Report counts from a reproducible fixture. Run the brief's Lake target and git diff --check on edited paths. Check staged changes separately and inspect untracked files. Record unrelated failures and continue narrower builds.

Return changed files, tested revision and dirty state, commands and results, declarations, dependency requests and one row per assigned topic. Use exact IDs. Return cross-cutting results separately for 01 and 04. Include a blocking reason for every incomplete item. Worker states are unsupported, blocked, partial and proved. Only 00 approves integrated after review with 04.

```text
ID | state | scoped behavior | implementation | theorem | product caller | positive test | rejected case | missing premise or remaining work
```

Use fully qualified Lean names. A narrower implementation stays partial against a broader topic. Prior evidence remains visible even if a scope is downgraded. Claims about an entire topic require the corresponding behavior, proof, product reachability and exercised controls.
