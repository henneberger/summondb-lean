# Shared implementation contract

Read [dispatch](README.md), your assignment and the exact section of [the inventory](../coverage.md). Work directly on main. Record the initial state before writing.

```sh
cd /Users/henneberger/summondb-lean
git branch --show-current
git rev-parse HEAD
git status --short
cat lean-toolchain lakefile.toml SummonDB/Tests/Architecture.lean
```

Stop writes on a branch mismatch. Preserve staged, unstaged and untracked work, including changes inside your scope. Prefer new focused modules and small additive changes to clean files. Leave concurrently edited files to their writer. Report blocked integration with a minimal patch description and continue independent implementation and proofs. No branch changes, worktrees, staging, commits, resets, stashes, pushes, cleanup, toolchain changes or delegation. Edit only assigned Lean files and your external report. Keep both references and all handoffs read-only.

## One production path

1. `Optimizer.optimize o q` takes an `OptimizationRequest` containing `plan : DAG.MultiRoot` and `sources : Schemas`. Invalid validation yields none. Preserve root order, multiplicity and empty roots. Graph inputs are relative offsets. A shared descendant can have different consumers. Never optimize each root separately.
2. `Rewrite/Contracts/Plan` packages `DAG.CertifiedPlan`. Its `Analysis` contains the canonical cached schema and facts. Use `lookup_sound`, `lookup_eq`, `validate_eq` and `refresh_eq`. Keep additional facts in the property infrastructure. Keep estimates separate from proofs. Source schemas alone do not constrain arbitrary DB values.
3. `Rewrite/Alternatives/Core` provides `Alternative.propose`, `certify` and `thenDo`. Supply unconditional exact output refinement and preserve all output schemas. Use `DAG.Refines`, `RefinesOutputs`, live consumer laws and `Rewrite/Proofs` for intermediate observations. A bag permutation alone cannot justify a change visible to LIMIT, windows or another root. Keep a legal fallback when a premise fails.
4. `DAG.Rule.offer` produces a finite list of certified alternatives. Use the descriptor, matcher, priority, family and phases in `Rewrite/Registry/Core`. Reuse expansion adapters or a direct generator. Preserve the original candidate. Use the shared traversal and existing scalar value versus filter-acceptance distinction. Do not add a pass pipeline. Prepare a family registry fragment and a positive changed-DAG witness for 00 to enable together. Leave existing registered lists unchanged until that gate.
5. `Optimizer/Pipeline/Candidate` composes the schedule and physical decisions. HEP uses the same registry through `Registry.saturate`. Exact and bounded search use `DP.choose`, `DP.Reaches` and `traceKernel`. Memo identity includes the DAG and policy within a fixed request and objective. Keep cost, cache validity and future choices consistent. Never import unary search, test drivers or Verification into production.
6. `Physical.Estimates` and `Physical.Policy` feed `Optimizer.objective` via `Cost.ResourceVector` and `ResourceWeights.price`. Prove cached price agreement. Selection uses modeled prices. Execution may use a verified fallback. `OptimizationResult.execute` runs the selected plan without replanning. Exact minimality ranges over the finite scheduled choices and configured physical depth. No global optimality or runtime accuracy claim follows.

## Reference audit and evidence

Treat both implementations as fallible. Use `~/orchiddb/cypher-lean/CypherLean/IR/catalog.tsv` for exact IDs and inspect its `CypherLean/Optimize/`. Compare `~/orchiddb/cypher-lean-opt-catalog/docs/optimization-catalog/content/catalog/` and that repository’s `CypherLean/Optimize/`. Find an intended behavior and a counterexample to missing premises. Restate them using local primitives. Never copy an AST, evaluator, proof assumption or optimizer. Use existing Calcite-style relational nodes and closed functions. Escalate missing IR semantics to 00.

Implement applicable work in priority order. Search for existing proofs first. Use Lean and mathlib with no sorry, admit, custom axioms, unsafe shortcuts or weakened tests. Respect the import matrix in Tests/Architecture. Use targeted builds, theorem examples, executable positive and negative guards, repeated roots and a shared diamond. Check new theorem dependencies with temporary `#print axioms` outside the checkout. Allowed dependencies are propext, Classical.choice and Quot.sound. Report measurements separately from modeled prices. If dependencies fail, record the first failing module and verify independent targets.

Return exact files, commands and outcomes, fully qualified declarations, minimal counterexamples, measurements, requested signatures and a product fixture. Include one row per assigned ID in the external report. Distinguish unsupported, blocked, partial and proved. Only 00 marks integrated.

```text
ID | status | behavior | Lean implementation | theorem | product caller | regression | premise or gap
```
