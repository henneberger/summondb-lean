import Lean.Data.Json
/-!
Lower a restricted fragment of DuckDB's canonical TPC-H SELECTs into grouped
partial producers and independently executable finalizers. Input is exclusively
the pinned tpch_queries() catalogue, never user SQL. Keep parameters in the
producer unless they can be evaluated against a retained key.
-/
private def String.containsSubstr (s needle : String) : Bool := (s.splitOn needle).length > 1
namespace SummonDB.Portfolio.Fold
open Lean
structure Query where
  canonical : String
  ast : Json
  types : List String
  deriving FromJson, ToJson, Inhabited

partial def tables (j : Json) : List String :=
  match j with
  | .arr xs => xs.toList.flatMap tables
  | .obj m =>
    if (j.getObjValAs? String "type").toOption == some "BASE_TABLE" then
      [((j.getObjValAs? String "table_name").toOption.getD "")]
    else m.fold (fun acc _ v => acc ++ tables v) []
  | _ => []

def cut (s sep : String) : String × String :=
  let xs := s.splitOn sep
  (xs.headD "", String.intercalate sep xs.tail!)

-- The renderer emits balanced parentheses and no parentheses in TPC-H literals.
def balanced (s : String) : Option (String × String) := do
  let mut depth := 1
  let mut n := 0
  for c in s.toList do
    if c == '(' then depth := depth + 1
    if c == ')' then depth := depth - 1
    if depth == 0 then return (s.take n, s.drop (n+1))
    n := n+1
  none

private def field (j : Json) (k : String) := (j.getObjVal? k).toOption.getD Json.null
private def str (j : Json) (k : String) := (j.getObjValAs? String k).toOption.getD ""
private def items (j : Json) (k : String) := ((field j k).getArr?.toOption.getD #[]).toList
private def nodeOf (q : Query) : Option Json := do
  let [stmt] := items q.ast "statements" | none
  let n := field stmt "node"
  guard (str n "type" == "SELECT_NODE" && (items n "select_list").length == q.types.length)
  return n

private def column (j : Json) : Option String := do
  guard (str j "type" == "COLUMN_REF")
  let [v] := items j "column_names" | none
  v.getStr?.toOption

private def args (j : Json) := (items j "arguments").map (field · "expression")

-- Only a plain cross product can be split at any of its inputs. Nested
-- subqueries in WHERE stay in the original SQL and count as dependencies.
private partial def inputs (j : Json) : Option (List String) := do
  guard (field j "sample" == .null)
  match str j "type" with
  | "BASE_TABLE" =>
    guard (str j "schema_name" == "" && str j "catalog_name" == "" &&
           field j "at_clause" == .null)
    return [str j "table_name"]
  | "JOIN" =>
    guard (str j "join_type" == "INNER" && str j "ref_type" == "CROSS" &&
           field j "condition" == .null)
    return (← inputs (field j "left")) ++ (← inputs (field j "right"))
  | _ => none

private def plain (n : Json) : Bool :=
  str n "type" == "SELECT_NODE" && str n "aggregate_handling" == "STANDARD_HANDLING" &&
  field n "sample" == .null && field n "qualify" == .null && field n "having" == .null &&
  (items (field n "cte_map") "map").isEmpty &&
  (items n "modifiers").all (fun x => ["ORDER_MODIFIER","LIMIT_MODIFIER"].contains (str x "type"))

-- From a validated projection, collect ordinary aggregate calls. Reject
-- aggregate modifiers and unrecognised scalar expressions. At the output
-- level the only supported composites are arithmetic on aggregates.
private partial def aggregates (j : Json) : Option (List String) := do
  match str j "class" with
  | "COLUMN_REF" | "CONSTANT" => return []
  | "FUNCTION" =>
    let f := str j "function_name"
    guard (field j "distinct" == .bool false && field j "filter" == .null &&
           field j "export_state" == .bool false && str j "schema" == "" &&
           str j "catalog" == "" && (items (field j "order_bys") "orders").isEmpty)
    if ["sum","avg","count_star"].contains f then
      guard ((args j).length == (if f == "count_star" then 0 else 1))
      return [f]
    guard (["/","*","-","+"].contains f)
    return (← (args j).mapM aggregates).flatten
  | _ => none

structure Measure where
  call : String
  op : String
  arg : String
  huge : Bool := false
  deriving BEq, Repr, Inhabited

def calls (s : String) : Option (List Measure) := do
  let mut ms := []
  for op in ["sum","avg","count_star"] do
    for chunk in (s.splitOn (op ++ "(")).drop 1 do
      let (arg,_) ← balanced chunk
      guard (!arg.containsSubstr "DISTINCT")
      ms := ms ++ [Measure.mk (op ++ "(" ++ arg ++ ")") op arg false]
  guard (!ms.isEmpty)
  return ms.eraseDups

structure Site where
  consumer : Nat
  fact : String
  deps : List String
  keys : List String
  source : String
  selectSql : String
  measures : List Measure
  tailSql : String
  aliases : List (String × String)
  predicate : Json
  wrapper : String := "@fold"
  deriving Inhabited

def csv (xs : List String) := String.intercalate ", " xs
def group (ks : List String) := if ks.isEmpty then "" else " GROUP BY " ++ csv ks

/-- Choose a single occurrence through which the input distributes. For a
correlated predicate, split the outer side only. A repeated subquery table
remains a whole pinned dependency. -/
def site (i : Nat) (q : Query) : Option Site := do
  let root ← nodeOf q
  let mut n := root
  let mut sql := q.canonical
  let mut wrapper := "@fold"
  let ctes := items (field root "cte_map") "map"
  if !ctes.isEmpty then
    let [cte] := ctes | none
    let (pre,cteSql) := cut sql " AS ("
    guard (pre == "WITH " ++ str cte "key")
    let (body,rest) ← balanced cteSql
    wrapper := pre ++ " AS (@fold)" ++ rest
    n := field (field cte "value") "query_node"
    sql := body
  guard (plain n && sql.startsWith "SELECT ")
  let (sel,fromSql) := cut (sql.drop 7) " FROM "
  let cols := sel.splitOn ", "
  let projections := items n "select_list"
  guard (cols.length == projections.length)
  let mut ms := []
  let mut aliases := []
  for ((proj,txt),pos) in (projections.zip cols).zipIdx do
    let ops ← aggregates proj
    let name := str proj "alias"
    if ops.isEmpty then
      let key ← column proj
      if name != "" then aliases := (name,key) :: aliases
    else
      -- For the catalogue's CTEs, the aggregate is forwarded by name.
      let k ← if ctes.isEmpty then some pos else do
        guard (!name.isEmpty)
        (items root "select_list").findIdx? (fun p => column p == some name)
      let typ ← q.types[k]?
      let measures ← calls txt
      guard (ops.mergeSort == (measures.map Measure.op).mergeSort)
      for m in measures do
        match m.op with
        | "count_star" => guard (typ == "BIGINT")
        | "avg" => guard (typ == "DOUBLE")
        | "sum" => guard (typ.startsWith "DECIMAL(38," || typ == "HUGEINT" ||
                   (typ == "DOUBLE" && str proj "function_name" == "/"))
        | _ => none
        ms := {m with huge := typ == "HUGEINT"} :: ms
  guard (!ms.isEmpty)
  let (body,ord) := cut fromSql " ORDER BY "
  let (src,gs) := cut body " GROUP BY "
  let keys ← (items n "group_expressions").mapM column
  let sets := items n "group_sets"
  guard (gs == csv keys && (if keys.isEmpty then sets.isEmpty else
         sets == [toJson (List.range keys.length)]))
  let fromNode := field n "from_table"
  let derived := str fromNode "type" == "SUBQUERY"
  let side := if derived then field (field fromNode "subquery") "node" else n
  if derived then
    guard (plain side && (items side "modifiers").isEmpty &&
           (items side "group_sets").isEmpty && src.startsWith "(SELECT ")
  let outer ← inputs (field side "from_table")
  let ts := tables n
  let some fact := ["lineitem","orders","partsupp","part","customer","supplier","nation","region"].find? (fun t =>
    outer.contains t && ts.count t == 1) | none
  let input := if derived then "(SELECT filename, " ++ src.drop 8 else src
  let source := if input == fact then "@unit"
                else if input.startsWith (fact ++ " ") then "@unit " ++ input.drop (fact.length+1)
                else input.replace (" " ++ fact ++ " ") (" @unit ")
  guard ((source.splitOn "@unit").length == 2)
  return {consumer := i, fact, deps := (ts.erase fact).eraseDups, keys,
          source, selectSql := sel, measures := ms.reverse, wrapper, aliases,
          predicate := field n "where_clause",
          tailSql := if ord.isEmpty then "" else " ORDER BY " ++ ord}

structure Candidate where
  fact : String
  deps : List String
  build : String
  readers : List (Nat × String)
  keys : List String
  whole : Bool := false
  -- Separate key sets and accumulator counts for one shared input scan.
  grains : List (List String × Nat) := []
  edges : List ((Nat × String) × (Nat × String)) := []
  deriving Repr, Inhabited

-- Deduplicate numerators shared between SUM and AVG. Keep distinct non-null
-- denominators. COUNT(*) is BIGINT, DuckDB SUM(INTEGER) is HUGEINT and Parquet
-- cannot store it losslessly without an explicit decimal conversion.
def lower (sites : List Site) (source : String) (keys : List String)
    (filters : List String) (ranges : List String) : Candidate := Id.run do
  let mut exprs : List String := []
  let mut readers := []
  for (s,j) in sites.zipIdx do
    let pred := filters[j]?.getD ""
    let filt := if pred == "" then "" else " FILTER (WHERE " ++ pred ++ ")"
    let mut sel := s.selectSql
    for (name,col) in s.aliases do
      sel := sel.replace (col ++ " AS " ++ name) name
    for m in s.measures do
      let value := if m.op == "count_star" then "count(*)" else "sum(" ++ m.arg ++ ")"
      let expr := value ++ filt
      let integer := m.huge
      let expr := if integer then "CAST(" ++ expr ++ " AS DECIMAL(38,0))" else expr
      let idx := exprs.idxOf expr
      if idx == exprs.length then exprs := exprs ++ [expr]
      let mut agg := s!"sum(m{idx})"
      if integer then agg := "CAST(" ++ agg ++ " AS HUGEINT)"
      if m.op == "count_star" then agg := "coalesce(" ++ agg ++ ",0)::BIGINT"
      if m.op == "avg" then
        let den := "count(" ++ m.arg ++ ")" ++ filt
        let k := exprs.idxOf den
        if k == exprs.length then exprs := exprs ++ [den]
        agg := s!"({agg}/nullif(sum(m{k}),0))"
      sel := sel.replace m.call agg
    let mut suffixSql := ranges[j]?.getD ""
    if !s.keys.isEmpty && !filt.isEmpty then
      let n := "count(*)" ++ filt
      let k := exprs.idxOf n
      if k == exprs.length then exprs := exprs ++ [n]
      suffixSql := suffixSql ++ (if suffixSql.isEmpty then " WHERE " else " AND ") ++ s!"m{k} > 0"
    let finalSql := "SELECT " ++ sel ++ " FROM @state" ++ suffixSql ++ group s.keys ++ s.tailSql
    readers := readers ++ [(s.consumer,s.wrapper.replace "@fold" finalSql)]
  let cols := (exprs.zipIdx.map fun (e,i) => e ++ s!" AS m{i}")
  let first := sites[0]!
  let aliases := sites.flatMap Site.aliases
  let keySql := keys.map fun k => ((aliases.lookup k).map (· ++ " AS " ++ k)).getD k
  return { fact := first.fact, deps := first.deps, keys, readers,
           build := "SELECT " ++ csv (["filename"] ++ keySql ++ cols) ++ " FROM " ++ source ++ group ("filename" :: keys) }

-- Match a single comparison to a constant DATE. Only such terms are safe
-- to move to the residual. For instance, shipdate < receiptdate still
-- needs the original row and stays in the measure filter.
private def dayComparison (j : Json) : Bool :=
  let rhs := field j "right"
  ["COMPARE_GREATERTHANOREQUALTO","COMPARE_GREATERTHAN","COMPARE_LESSTHAN",
   "COMPARE_LESSTHANOREQUALTO","COMPARE_EQUAL"].contains (str j "type") &&
  column (field j "left") == some "l_shipdate" && str rhs "class" == "CAST" &&
  str (field rhs "type_expr") "type_name" == "date" &&
  str (field rhs "child") "class" == "CONSTANT"

/-- Pair the AST's top-level conjuncts with canonical SQL fragments. Walk
balanced groups so BETWEEN's AND and nested predicates stay intact. -/
def daily (s : Site) : Option (String × String) := do
  let ("@unit",p) := cut s.source " WHERE " | none
  guard (s.deps.isEmpty && s.fact == "lineitem")
  if dayComparison s.predicate then return ("", " WHERE " ++ p)
  guard (str s.predicate "type" == "CONJUNCTION_AND" && p.startsWith "(" && p.endsWith ")")
  let mut pending := p.drop 1 |>.dropRight 1
  let mut dates := []
  let mut rest := []
  for (term,i) in (items s.predicate "children").zipIdx do
    if i > 0 then
      guard (pending.startsWith " AND ")
      pending := pending.drop 5
    guard (pending.startsWith "(")
    let (txt,after) ← balanced (pending.drop 1)
    pending := after
    let sql := "(" ++ txt ++ ")"
    if dayComparison term then dates := sql :: dates else rest := sql :: rest
  guard (pending.isEmpty && !dates.isEmpty)
  return (String.intercalate " AND " rest.reverse, " WHERE " ++ String.intercalate " AND " dates.reverse)

private def membership (q : Query) : Option (Json × Json × String × String) := do
  let n ← nodeOf q
  guard (plain n)
  let whereNode := field n "where_clause"
  guard (str whereNode "type" == "CONJUNCTION_AND")
  let [member,_,join] := items whereNode "children" | none
  guard (str member "subquery_type" == "ANY" && str member "comparison_type" == "COMPARE_EQUAL")
  let subNode := field (field member "subquery") "node"
  let [projected] := items subNode "select_list" | none
  let [grouped] := items subNode "group_expressions" | none
  let [table] ← inputs (field subNode "from_table") | none
  let groupedKey ← column grouped
  let probe ← column (field member "child")
  guard (column projected == some groupedKey && str join "type" == "COMPARE_EQUAL" &&
         column (field join "left") == some probe && column (field join "right") == some groupedKey &&
         field subNode "where_clause" == .null && (items subNode "modifiers").isEmpty)
  return (n,subNode,table,groupedKey)

private def thresholdShape (q : Query) : Option (String × String × String) := do
  let (n,subNode,table,groupedKey) ← membership q
  let cmp := field subNode "having"
  let measure := field cmp "left"
  guard (str cmp "type" == "COMPARE_GREATERTHAN" &&
         str (field cmp "right") "class" == "CONSTANT" && (← aggregates measure) == ["sum"])
  let [arg] := args measure | none
  let col ← column arg
  let output ← (items n "select_list").getLast?
  let [outArg] := args output | none
  guard ((← aggregates output) == ["sum"] && column outArg == some col &&
         q.types.getLast?.any (·.startsWith "DECIMAL(38,"))
  return (table,groupedKey,col)

/-- A grouped threshold is not distributive. Materialize its qualifying
keys and exact sums together, under a whole-table pin. A key can cross the
threshold after any change. The final join still multiplies duplicates. -/
def threshold (q : Query) (i : Nat) : Option Candidate := do
  let (table,groupedKey,col) ← thresholdShape q
  let (outer,sub) := cut q.canonical "ANY("
  let (body,rest) ← balanced sub
  let (key,fromSql) := cut (body.drop 7) " FROM "
  let (fact,having) := cut fromSql (" GROUP BY " ++ key ++ " HAVING ")
  let [m] ← calls having | none
  guard (m.op == "sum" && m.arg == col && fact == table && key == groupedKey &&
         table == "lineitem" && groupedKey == "l_orderkey" && col == "l_quantity" &&
         outer.endsWith (" , " ++ fact ++ " WHERE ((o_orderkey = ") &&
         outer.startsWith "SELECT " && outer.containsSubstr m.call &&
         rest.containsSubstr ("o_orderkey = " ++ key))
  let build := "SELECT " ++ key ++ ", " ++ m.call ++ " AS " ++ m.arg ++
               " FROM @unit GROUP BY " ++ key ++ " HAVING " ++ having
  let reader := (outer.replace (" , " ++ fact ++ " WHERE ") " , @state WHERE ") ++
                "ANY(SELECT " ++ key ++ " FROM @state)" ++ rest
  return {fact, deps := [], build, readers := [(i,reader)], keys := [key], whole := true}

def candidates (qs : List Query) (joint : Bool) : List Candidate := Id.run do
  let sites := qs.zipIdx.filterMap fun (q,i) => site i q
  let mut out := sites.map fun s => lower [s] s.source s.keys [] []
  out := out ++ qs.zipIdx.filterMap fun (q,i) => threshold q i
  let ds := sites.filterMap fun s => (daily s).map fun d => (s,d)
  -- Pairwise synthesis avoids multiplying unrelated high-cardinality keys.
  if joint then
    for (a,x) in ds do
      for (b,y) in ds do
        if a.consumer < b.consumer && a.fact == b.fact then
          let ks := (a.keys ++ b.keys).eraseDups
          let fixed := [a,b].map fun s => (cut s.source " WHERE ").2
          out := lower [a,b] "@unit" ks fixed [] :: out
          let ks := ("l_shipdate" :: ks).eraseDups
          out := lower [a,b] "@unit" ks [x.1,y.1] [x.2,y.2] :: out
  return out

end SummonDB.Portfolio.Fold
