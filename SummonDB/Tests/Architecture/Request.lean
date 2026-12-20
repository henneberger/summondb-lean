import SummonDB.Optimizer.Request.Types

-- Request construction must remain independent of the rule catalog and search.
run_cmd do
  for name in (← Lean.getEnv).header.moduleNames do
    for layer in [`SummonDB.Rules, `SummonDB.Search, `SummonDB.Stream,
                  `SummonDB.Physical.Planning, `SummonDB.Optimizer.Execution] do
      if layer.isPrefixOf name then
        throwError "Request types transitively import {name}"
