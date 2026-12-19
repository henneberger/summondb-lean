# 09 — Join transformations and enumeration

Own legal join transformations and enumeration, from two-input simplification through multiway DAG alternatives.

Read [shared instructions](shared.md) before editing. Work on main in the shared checkout. Start after the [wave 3 release](README.md#queue).

## Ownership

- `SummonDB/Rules/Join/`
- `SummonDB/Rules/JoinOrder/`
- `SummonDB/Tests/Rules/Join/`

Read Rules/Join/PushDown.lean, Semantics/Joins.lean and Metadata/Schema.lean. Compare JoinOrder, JoinElim, OuterReorder, SemiJoinReduce and the reference DP cost routines.

Use 02 for keys and guaranteed properties, 08 for predicate facts, 07 for memoization and selection, 05 for prices and 12 for implementations. Send join-related predicate evidence to 08. Keep a single search engine.

## Implementation sequence

1. Establish occurrence-aware input, predicate and output mappings. Prove the permutations restoring the public schema. Track legality for lateral bindings, outer joins and ordered consumers.
2. Implement elimination, self-join reduction, null rejection, outer-to-inner conversion, semi and anti reductions, predicate derivation and pushdown into individual inputs. Require existence and uniqueness separately.
3. Extract legal join regions and generate connected, left-deep and bushy alternatives. Support disconnected components, star plans, interesting orders and explicit cross-product fallback. Protect shared subgraphs referenced outside the region.
4. Expose greedy, heuristic and randomized proposals as bounded exploration hints. Supply exact enumeration with a coverage proof for the declared region. Use 07’s DP tables and 05’s price interface.

## Proof and regression gates

Prove bag multiplicity, column identity and every reorder side condition. Exclude unsafe reorderings for exact order or tied limits. Give the coordinator a small independent enumeration specification and counterexamples to unsound pruning.

Test aliases of one table, composite nullable keys, duplicate matches, empty inputs, disconnected graphs, outer-join dependencies, order-sensitive windows and a shared build used both inside and outside a reordered region.

## Build and return

Build the specific modules you change. Create the test module below in your owned test directory.

```sh
lake build SummonDB.Rules.Join.PushDown
lake build SummonDB.Tests.Rules.Join.Acceptance
```

Return the [evidence report](shared.md#return-to-the-coordinator) for [your scope](coverage.md#owner-09). Include the exported interface other workers can consume and every outstanding obligation.
