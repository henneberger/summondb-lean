# Coordinator and Phase 0

Own the architecture, shared interfaces, integration, evidence and final acceptance. Stay on main in /Users/henneberger/summondb-lean. Follow the [shared checkout precautions](shared.md). Keep all workers stopped until the initial release gate passes.

## Exclusive ownership

- SummonDB.lean, SummonDB/IR.lean, SummonDB/Optimizer.lean and SummonDB/Optimizer/
- SummonDB/Rules/Schedule.lean, SummonDB/Verification/ and the central coverage audit
- Existing files directly in SummonDB/Tests/, including Architecture.lean and Public.lean, plus new cross-family integration tests
- lakefile.toml, lake-manifest.json, lean-toolchain, .github/ and handoffs/

During Phase 0, make the minimum shared changes in future worker directories. After release, explicitly transfer each directory to its worker. Coordinate signature changes through its current owner. Keep one writer per file. Existing staged changes must survive this process.

## Baseline and contracts

1. Record branch, HEAD, porcelain status, toolchain, reference revisions and baseline lake build output. Inspect the actual sources before naming any new API. The current graph uses relative references, the pass proof requires exact results, and exact DP minimizes over scheduled pass subsequences. Preserve those guarantees through migration.
2. Establish shared graph identity and output mapping around DAG.Core, Inputs, Replacement and Traversal. Specify binding, schema, multiplicity, order, NULL and constraint obligations. Provide a compiled diamond example with two outputs and one shared producer.
3. Separate certified facts, statistical estimates and objective prices. Fix the common occurrence key, cardinality interval, resources, required and delivered properties, alternative submission, rule evidence and budget interfaces. Use the existing modules and provide executable default instances. Do not introduce placeholder implementations or axioms.
4. Freeze the ownership of declarations that cross boundaries. Agent 01 owns scalar and relational denotation. Agent 04 owns graph operations. Agent 02 owns guaranteed metadata. Agent 03 owns estimates. Agent 05 owns resource prices. Agent 06 owns proof-carrying rule execution. Agent 07 owns search. The coordinator combines them at the optimizer boundary.
5. Keep the architecture test in force. Search receives alternatives and scores through interfaces. Rules submit transformations without importing search. Cost consumes statistics. Translate a need for a new dependency into a reviewed design change. Add Lake targets and allowed import edges for Physical, Storage and Stream before assigning those new directories. Use SummonRules for Rules/Graph and Rules/Storage. Verify existing library globs for nested Rules and Tests.
6. Publish a tested path from one rule through HEP, exact search, bounded search and schema checking. Exercise invalid inputs and order-sensitive consumers. Publish a representative physical refinement and an intentionally rejected unsupported alternative.
7. Verify the inventory links against the two reference checkouts. Establish the auto-checkable coverage record under Verification. The Markdown inventory assigns work. The Lean audit checks implementation evidence.

## Release gate

Run these commands and build any newly registered targets. Publish actual signatures, the build result, test paths, active owners and the next integration point to each released worker.

```sh
lake build SummonIR SummonSemantics SummonDAG SummonMetadata
lake build SummonStatistics SummonCost SummonRewrite SummonRules SummonSearch
lake build SummonOptimizer SummonVerification SummonTests
lake build
git diff --check
git diff --cached --check
```

Do not release ownership with a broken base, conflicting paths or speculative APIs. Use [the queue](README.md) to dispatch ready assignments.

## Overlap decisions

| Boundary | Decision |
|---|---|
| Predicate movement | 08 owns orchestration. 09 implements join-specific steps, 10 aggregate, window and set steps, 11 reuse steps, 12 access steps. 08 can integrate returned proofs in its own directory. |
| Join ordering | 09 enumerates lawful candidates. 07 schedules exploration and pruning. 05 scores. 12 refines implementations. |
| Recursion | 01 defines semantics. 11 provides generic relational transformations. 14 specializes through those interfaces. |
| Distribution and ordering | 02 certifies delivered properties. 07 tracks requirements. 12 provides enforcers. 05 charges for them. |
| Storage and streaming | 12 owns access dispatch. 13 owns storage-specific kernels. 15 owns event and state behavior. 11 owns generic reuse. |
| Metadata and feedback | 02 certifies constraints. 03 owns observed distributions and feedback. 05 owns cost calibration. |
| Aggregate costs | 10 supplies verified logical alternatives, 12 implementation choices and 05 every price. |

## Acceptance and recovery

Run narrow builds first and integrate one family at a time. Compare exact results on small graphs with Verification.Exhaustive, keeping its schedule-specific scope explicit. For larger search spaces provide an independent finite oracle. Check every selected plan’s schema, graph validity, observations and applicable resource constraints. Run a clean build in a coordinator-only maintenance window after workers stop writing. Keep the shared cache intact during parallel work.

Track every ID exactly once. Record independent fields for implemented, proven, integrated and regression tested. Record premises, unsupported cases, blockers and next owner separately. Check that declarations resolve and inspect theorem statements. A linked lemma covering only a special case leaves the broader topic open. Report coverage by category with unresolved IDs, including any catalog topic that conflicts with the closed IR or requires an unavailable backend.
