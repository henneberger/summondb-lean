import SummonDB

-- Keep the reference semantics and retired optimizer APIs out of the public import.
run_cmd do
  let env ← Lean.getEnv
  for n in [`SummonDB.DP.run, `SummonDB.DP.solve, `SummonDB.DP.states,
            `SummonDB.Optimizer.graph, `SummonDB.Optimizer.graphAggregate,
            `SummonDB.Optimizer.outputs, `SummonDB.Optimizer.checked,
            `SummonDB.Optimizer.checkedReport, `SummonDB.Optimizer.checkedGraph,
            `SummonDB.Optimizer.execute, `SummonDB.DAG.optimize, `SummonDB.DAG.search,
            `SummonDB.DAG.searchPrefix, `SummonDB.DAG.hep, `SummonDB.DAG.hepGraph,
            `SummonDB.DAG.OutputAction, `SummonDB.DAG.Pass.outputs,
            `SummonDB.DAG.Node.alias, `SummonDB.DAG.Node.empty, `SummonDB.DAG.Node.rowNumber,
            `SummonDB.DAG.Node.filterPair, `SummonDB.DAG.Node.filterUnion, `SummonDB.DAG.Node.filterProject,
            `SummonDB.DAG.perfect, `SummonDB.DAG.bounded,
            `SummonDB.Catalog, `SummonDB.Expr.call, `SummonDB.Aggregate.call,
            `SummonDB.Plan, `SummonDB.Rule, `SummonDB.Optimizer.tree,
            `SummonDB.optimizeDP, `SummonDB.AggregatePlan, `SummonDB.Optimizer.aggregate,
            `SummonDB.DAG.Reference.Term, `SummonDB.perfect, `SummonDB.bounded] do
    if env.contains n then throwError "unexpected API {n}"
