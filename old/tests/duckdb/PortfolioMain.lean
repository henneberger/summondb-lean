import DuckDBTest.Workload
import SummonDB.Portfolio.Online
import SummonDB.Portfolio.Publish

open Lean SummonDB.Portfolio SummonDB.Adapters.Iceberg.Workload

def main (args : List String) : IO Unit := do
  if args == ["serve"] then return ← Online.serve
  let data ← (← IO.getStdin).getLine
  let response := Json.parse data >>= fun j =>
    if args == ["workload"] then fromJson? j >>= DuckDBTest.Workload.plan
    else if args == ["publish"] then toJson <$> Publish.validate j
    else do
      let demand ← if args == ["learn"] then Demand.fromHistory <$> fromJson? j
                   else Demand.fromBatch <$> fromJson? j
      optimize demand
  match response with
  | .ok r => IO.println r.compress
  | .error e => throw (IO.userError e)
