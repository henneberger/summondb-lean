# SummonDB

SummonDB is a Lean database optimizer for multi-root query DAGs. A frontend
supplies a plan and source schemas. The optimizer validates the plan, explores
logical rewrites and physical choices, and returns a plan with proofs about
its semantics and cost.

## Choose an import

| Import | Use it to |
| --- | --- |
| `SummonDB.Optimizer.Request.Types` | Build requests, describe source capabilities and carry prepared plans. |
| `SummonDB.Optimizer.Planning` | Configure an optimizer and select a certified plan without loading execution backends. |
| `SummonDB.Optimizer` | Run plans and maintain incremental results. |
| `SummonDB` | Include additional integrations such as Iceberg. |

```lean
import SummonDB.Optimizer.Planning

open SummonDB

def planQuery (q : OptimizationRequest) :=
  let o : Optimizer := { stats := { rows := fun _ => 100, selectivity := fun _ => 1000 } }
  o.optimize q
```

The example uses constant statistics. Applications can supply their own estimates,
resource prices and rule registry in `Optimizer`. Set query-specific choices
such as the search strategy, disabled rules and available indexes on
`OptimizationRequest`.

## Follow a query

1. [Optimize](SummonDB/Optimizer/Pipeline/Optimize.lean) checks the input DAG
   against the source schemas. Invalid input returns `none`.
2. [Candidate](SummonDB/Optimizer/Pipeline/Candidate.lean) starts with the original
   plan and builds search steps from the rule schedule and request strategy.
   [Physical availability](SummonDB/Physical/Availability.lean) filters possible
   implementations using source indexes and input ordering.
3. [Objective](SummonDB/Optimizer/Objective.lean) prices resources with optional
   update and feedback adjustments. The search compares candidate prices.
4. [OptimizationResult](SummonDB/Optimizer/Result/Core.lean) records the selected
   DAG, policy and certificate. The price cannot exceed the initial candidate's
   price. A complete certificate proves optimality among candidates reachable
   through the configured steps. The steps and physical depth limit that set.

## Extend the optimizer

- Put frontend lowering outside the optimizer. Use `IR`, `Semantics` and `DAG`
  for shared operators, their meaning and graph invariants.
- Put proven facts in `Metadata` and estimates in `Statistics`. Use facts to
  justify rewrites and estimates to rank alternatives.
- Add transformations under `Rules/<family>` and register them with the family.
  `Rewrite` owns the shared rule interfaces. `Search` operates on candidates
  without importing the catalog.
- Add implementation choices in `Physical`. Keep source-specific code in
  `Storage` and runtime dispatch in `Optimizer/Execution`. A new physical
  decision needs eligibility, pricing and execution correctness checks.

## Verify changes

```sh
lake build SummonDB.Tests.Architecture.Request SummonDB.Tests.Architecture.Planning
lake build SummonDB.Tests.Architecture SummonDB.Tests.ArchitecturePipeline
```

The first command checks the public import boundaries. The second checks layer
dependencies and exercises the pipeline against enumerated alternatives.
Run `lake build` for all default targets. See [improvements.md](improvements.md)
for planned optimizer features.
