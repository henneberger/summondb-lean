import SummonDB.Portfolio.JoinFactors
import SummonDB.Portfolio.MeasureFactors

/-!
Run with `lake env lean --run tests/duckdb/MeasureFactors.lean /path/to/duckdb`
after building icebergPortfolio. Uses DuckDB 2.0.1 as both
serializer and execution oracle. Exercises nullable keys, duplicated rows,
cross-file groups, SQL empty-input semantics and residual filtering.
-/

open Lean SummonDB.Portfolio.Fold

private def fixture :=
  "CREATE TEMP TABLE transactions(filename VARCHAR,posted_on DATE,method VARCHAR," ++
  "gross DECIMAL(15,2),rebate DECIMAL(15,2)); " ++
  "INSERT INTO transactions VALUES ('a','1993-12-24','AIR',5.20,NULL)," ++
  "('a','1994-01-12','AIR',100.00,NULL),('a','1994-01-12','AIR',NULL,0.06)," ++
  "('b','1994-01-12','AIR',20.00,0.05),('b','1994-01-12','AIR',20.00,0.05)," ++
  "('b','1994-01-13','SHIP',30.50,0.09),('b','1996-02-19','AIR',NULL,NULL); " ++
  "CREATE TEMP TABLE sales AS SELECT filename,posted_on AS event_date, " ++
  "method AS channel,gross AS amount FROM transactions; "

private def sql (exe text : String) : IO Json := do
  let result ← IO.Process.output {cmd := exe, args := #["-no-agent","-json","-bail","-c",fixture ++ text]}
  if result.exitCode != 0 then throw <| IO.userError (text ++ "\n" ++ result.stderr)
  let raw := result.stdout
  let rows ← IO.ofExcept (Json.parse raw >>= Json.getArr?)
  let some r := rows[0]? | throw <| IO.userError "missing result"
  return r

private def bind (exe statement : String) : IO Query := do
  let lit := "'" ++ statement.replace "'" "''" ++ "'"
  let row ← sql exe ("SELECT json_serialize_sql(" ++ lit ++ ") AS ast, " ++
    "json_deserialize_sql(ast) AS canonical, (SELECT list(column_type) FROM (DESCRIBE " ++
    statement ++ ")) AS types")
  let q : Query ← IO.ofExcept (fromJson? row)
  let [table] := tables q.ast | return q
  let meta ← sql exe ("SELECT list([column_name,column_type]) AS columns FROM (DESCRIBE " ++ table ++ ")")
  let columns ← IO.ofExcept (meta.getObjValAs? (List (String × String)) "columns")
  return {q with inputTypes := some columns}

private def calendar :=
  "SELECT date_trunc('month',posted_on) AS bucket, sum(gross*(1-rebate)) AS net, " ++
  "avg(gross) AS avg_price, count(*) AS n FROM transactions WHERE method='AIR' " ++
  "AND posted_on >= DATE '1994-01-01' GROUP BY bucket ORDER BY bucket"

private def discount :=
  "SELECT sum(gross*rebate) AS disc, count(rebate) AS hits " ++
  "FROM transactions WHERE method='AIR' AND posted_on < DATE '1995-01-01'"

private def verify (exe : String) (qs : List Query) (c : Candidate) : IO Unit := do
  for (i,reader) in c.readers do
    let direct := qs[i]!.canonical
    let actual := reader.replace "@state" "contributions"
    let build := c.build.replace "@unit" c.fact
    let result ← sql exe ("CREATE TEMP TABLE contributions AS " ++ build ++
      "; CREATE TEMP TABLE expected AS " ++ direct ++ "; CREATE TEMP TABLE actual AS " ++ actual ++
      "; SELECT ((SELECT count(*) FROM ((FROM expected EXCEPT ALL FROM actual) UNION ALL " ++
      "(FROM actual EXCEPT ALL FROM expected)))=0 AND " ++
      "(SELECT list((column_name,column_type)) FROM (DESCRIBE expected))=" ++
      "(SELECT list((column_name,column_type)) FROM (DESCRIBE actual))) AS ok")
    unless (result.getObjValAs? Bool "ok").toOption == some true do
      throw <| IO.userError (build ++ "\n" ++ actual)

def main (args : List String) : IO Unit := do
  let exe := args.headD ".lake/build/duckdb-test/sdk/duckdb"
  let a ← bind exe calendar
  let b ← bind exe discount
  let d ← bind exe "SELECT count(DISTINCT rebate) FROM transactions"
  let empty ← bind exe "SELECT count(*), count(rebate), avg(rebate) FROM transactions WHERE method='NONE'"
  let alt ← bind exe (discount.replace "method='AIR'" "rebate < 0.08")
  let disj ← bind exe (discount.replace " AND " " OR ")
  let [_,_,lifted,fixed] := measureFactors [a,b] true | throw <| IO.userError "missing shared predicate"
  let [_,_,other] := measureFactors [a,alt] true | throw <| IO.userError "missing variable predicate"
  let changed ← bind exe (discount.replace "1995-01-01" "1996-02-01")
  unless (measureFactors [a,b,d] false).length == 2 &&
      (measureFactors [a,disj] true).length == 3 &&
      (measureFactors [a,changed] true).map Candidate.build == (measureFactors [a,b] true).map Candidate.build &&
      lifted.keys.contains "method" && !fixed.keys.contains "method" &&
      (fixed.build.splitOn "sum((gross * rebate))").length == 2 &&
      (fixed.build.splitOn "FILTER (WHERE rebate IS NOT NULL)").length == 2 &&
      (other.build.splitOn "FILTER (WHERE rebate IS NOT NULL)").length == 1 do
    throw <| IO.userError "predicate or product reuse regression"
  -- Incomparable grouping dimensions must not force a cross product.
  let daily ← bind exe "SELECT method, sum(gross*(1-rebate)) AS net FROM transactions WHERE posted_on < DATE '1996-01-01' GROUP BY method"
  let price ← bind exe "SELECT sum(gross*rebate) AS disc FROM transactions WHERE rebate < 0.08 AND posted_on >= DATE '1993-01-01'"
  let later ← bind exe "SELECT sum(gross*rebate) AS disc FROM transactions WHERE rebate < 0.10 AND posted_on >= DATE '1994-01-01'"
  let [pair] := MeasureFactors.separateGrains [daily,price] | throw <| IO.userError "missing grain pair"
  let [rev] := MeasureFactors.separateGrains [later,daily] | throw <| IO.userError "missing reverse pair"
  unless pair.build == rev.build && pair.grains.length == 2 &&
      (pair.build.splitOn " FROM @unit").length == 2 &&
      (pair.build.splitOn " AS __product").length == 2 do
    throw <| IO.userError "shared scan depends on binding or consumer order"
  verify exe [daily,price] pair
  verify exe [later,daily] rev
  let sales ← bind exe "SELECT channel, sum(amount), count(*) FROM sales WHERE amount >= 2 GROUP BY channel"
  let month ← bind exe "SELECT date_trunc('month',event_date) AS m, count(amount) FROM sales WHERE amount >= 2 GROUP BY m"
  let typedAvg ← bind exe "SELECT avg(amount) FROM sales"
  let unsafeAvg := {typedAvg with inputTypes := none}
  unless (measureFactors [unsafeAvg] true).isEmpty && (measureFactors [typedAvg] true).length == 1 do
    throw <| IO.userError "AVG requires bound input types"
  unless (measureFactors [sales,month,unsafeAvg] true).length == 4 do
    throw <| IO.userError "generic fact dispatch or AVG guard"
  for qs in [[a,b],[a,alt],[a,disj],[empty],[typedAvg],[a,changed],[sales,month]] do
    for c in measureFactors qs true do verify exe qs c
  let joined ← bind exe "SELECT t.method, count(*) AS n FROM transactions t JOIN sales s ON t.posted_on=s.event_date GROUP BY t.method"
  let ambiguous ← bind exe "SELECT method, count(*) AS n FROM transactions t JOIN sales s ON posted_on=event_date GROUP BY method"
  let plans := joinFactors [joined] true
  unless !plans.isEmpty && (joinFactors [ambiguous] true).isEmpty do
    throw <| IO.userError "join factors require explicit column ownership"
  for c in plans do verify exe [joined] c
  IO.println "Shared measures, NULL masks, changed bindings and qualified joins OK"
