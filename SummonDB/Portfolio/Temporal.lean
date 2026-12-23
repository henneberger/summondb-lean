import SummonDB.Portfolio.Fold

/-! Generic aggregate binding and finalization for measure factors. -/
namespace SummonDB.Portfolio.Fold
namespace Temporal
open Lean

def field (j : Json) (key : String) := (j.getObjVal? key).toOption.getD Json.null
def txt (j : Json) (key : String) := ((field j key).getStr?).toOption.getD ""
def items (j : Json) (key : String) :=
  ((field j key).getArr?.toOption.getD #[]).toList

private def ident (s : String) :=
  !s.isEmpty && s.toList.all (fun c => c.isAlphanum || c == '_') &&
  !s.startsWith "__temporal" && s != "filename"

def col (j : Json) : Option String := do
  guard (txt j "type" == "COLUMN_REF")
  let [v] := items j "column_names" | none
  let name ← v.getStr?.toOption
  guard (ident name)
  return name

def args (j : Json) := (items j "arguments").map (field · "expression")

private def ordinary (j : Json) :=
  txt j "class" == "FUNCTION" && txt j "schema" == "" && txt j "catalog" == "" &&
  field j "distinct" == .bool false && field j "export_state" == .bool false &&
  field j "filter" == .null && (items (field j "order_bys") "orders").isEmpty

def dateKey (j : Json) : Option (String × Nat) := do
  guard (ordinary j && txt j "function_name" == "date_trunc")
  let [period,arg] := args j | none
  let k ← col arg
  let lit := field period "literal"
  guard (txt lit "kind" == "STRING")
  let level ← ["year","month","day"].idxOf? (txt lit "text").toLower
  return (k,level)

-- Only row-local predicates are movable. Keep each referenced column once
-- in the shared key, even across differing literals and disjunctions.
partial def refs (j : Json) : Option (List String) := do
  if let some k := col j then return [k]
  let children ← match txt j "class" with
    | "CONSTANT" => some []
    | "CAST" => if (txt (field j "type_expr") "type_name").toLower == "date" then
        some [field j "child"] else none
    | "COMPARISON" => some [field j "left",field j "right"]
    | "BETWEEN" => some [field j "input",field j "lower",field j "upper"]
    | "CONJUNCTION" => some (items j "children")
    | "OPERATOR" => if ["COMPARE_IN","COMPARE_NOT_IN"].contains (txt j "type") then
        some (items j "children") else none
    | _ => none
  return (← children.mapM refs).flatten

-- Reuse the canonical representation for output names and arithmetic.
private partial def arithmetic (j : Json) : Bool :=
  if (col j).isSome then true
  else if txt j "class" == "CONSTANT" then ["INTEGER","DECIMAL"].contains (txt (field j "literal") "kind")
  else ordinary j && ["+","-","*"].contains (txt j "function_name") &&
    (args j).length == 2 && (args j).all arithmetic

structure Agg where
  call : String
  op : String
  parts : List String
  huge : Bool

private def agg (q : Query) (j : Json) (typ : String) (selectSql : String) : Option Agg := do
  guard (ordinary j)
  let op := txt j "function_name"
  guard (["count","count_star","avg","sum"].contains op)
  let (_,after) := cut selectSql (op ++ "(")
  let (arg,_) ← balanced after
  let call := op ++ "(" ++ arg ++ ")"
  if op == "count_star" then
    guard ((args j).isEmpty && typ == "BIGINT")
    return ⟨call,op,["count(*)"],false⟩
  let [input] := args j | none
  guard (arithmetic input)
  let count := "count(" ++ arg ++ ")"
  if op == "count" then
    guard (typ == "BIGINT")
    return ⟨call,op,[count],false⟩
  if op == "avg" then
    let name ← col input
    guard (typ == "DOUBLE" && (q.inputTypes.getD []).lookup name == some "DECIMAL(15,2)")
  else guard (typ == "HUGEINT" || typ.startsWith "DECIMAL(38,")
  let sum := "sum(" ++ arg ++ ")"
  let huge := typ == "HUGEINT"
  let total := if huge then "CAST(" ++ sum ++ " AS DECIMAL(38,0))" else sum
  return ⟨call,op,if op == "avg" then [total,count] else [total],huge⟩

-- This grammar has no commas or parentheses in literal or alias names.
-- Split only the outer SELECT list, keeping date_trunc's two arguments
-- together. This also separates repeated measurements with distinct names.
private def selectParts (s : String) : Option (List String) := do
  let mut depth := 0
  let mut acc := []
  let mut curr := ""
  for c in s.toList do
    if c == '(' then depth := depth + 1
    if c == ')' then
      guard (depth > 0)
      depth := depth - 1
    if c == ',' && depth == 0 then
      acc := curr.trim :: acc
      curr := ""
    else curr := curr.push c
  guard (depth == 0)
  return (curr.trim :: acc).reverse

structure Consumer where
  i : Nat
  fact : String
  date : String
  grain : Nat
  dims : List String
  selectSql : List String
  tailSql : String
  measures : List (Option (Agg × Bool))
  deriving Inhabited

def root (q : Query) (scalar := false) : Option Json := do
  let [statement] := items q.ast "statements" | none
  let n := field statement "node"
  let src := field n "from_table"
  guard (txt n "type" == "SELECT_NODE" && txt src "type" == "BASE_TABLE" &&
         txt src "schema_name" == "" && txt src "catalog_name" == "" && txt src "alias" == "" &&
         field src "sample" == .null && field src "at_clause" == .null &&
         (items src "column_name_alias").isEmpty && (items (field n "cte_map") "map").isEmpty)
  guard (field n "sample" == .null && field n "having" == .null && field n "qualify" == .null &&
         txt n "aggregate_handling" == "STANDARD_HANDLING" &&
         (items n "select_list").length == q.types.length)
  let groups := items n "group_expressions"
  guard (if groups.isEmpty then scalar && (items n "group_sets").isEmpty
         else items n "group_sets" == [toJson (List.range groups.length)])
  for m in items n "modifiers" do
    guard (txt m "type" == "ORDER_MODIFIER")
    for o in items m "orders" do
      let expr := field o "expression"
      guard ((col expr).isSome || txt expr "class" == "CONSTANT" || (dateKey expr).isSome)
  return n

def parseAggregate (q : Query) (i : Nat) (general : Bool) : Option Consumer := do
  let n ← root q general
  let fact := txt (field n "from_table") "table_name"
  guard (ident fact &&
         (fact.toList.head?.any fun c => c.isAlpha || c == '_'))
  let (sel,tailSql) := cut q.canonical (" FROM " ++ fact)
  guard (sel.startsWith "SELECT " && (tailSql.startsWith " GROUP BY " || tailSql.startsWith " WHERE " ||
    (general && tailSql.isEmpty)))
  let whereNode := field n "where_clause"
  let keys ← if whereNode == .null then some [] else refs whereNode
  let projections := items n "select_list"
  let (date,grain) ← match projections.filterMap (fun j => dateKey j) with
    | [key] => some key
    | [] => if general then some ("",2) else none
    | _ => none
  let mut measures := []
  let mut dims := keys
  let cols ← selectParts (sel.drop 7)
  guard (cols.length == projections.length)
  for ((p,t),sql) in (projections.zip q.types).zip cols do
    let alias := txt p "alias"
    guard (alias.isEmpty || ident alias)
    if let some k := col p then
      guard (k != date)
      dims := k :: dims
      measures := none :: measures
    else if (dateKey p).isNone then
      let m ← agg q p t sql
      measures := some (m,alias.isEmpty) :: measures
    else measures := none :: measures
  guard (measures.any Option.isSome)
  for g in items n "group_expressions" do
    if let some k := col g then
      guard (projections.any fun p => col p == some k || txt p "alias" == k)
    else guard (dateKey g == some (date,grain) || txt (field g "literal") "kind" == "INTEGER")
  return ⟨i,fact,date,if keys.contains date || (q.inputTypes.getD []).lookup date != some "DATE" then 2 else grain,
          (dims.eraseDups.erase date),cols,tailSql,measures.reverse⟩

def reader (parts : List String) (s : Consumer) (stem := "__temporal")
    (special : Agg → Option String := fun _ => none) : Nat × String := Id.run do
  let mut rewritten := []
  let name := fun part => stem ++ toString (parts.idxOf part)
  for (sql,opt) in s.selectSql.zip s.measures do
    let some (m,unnamed) := opt | do
      rewritten := sql :: rewritten
      continue
    let total := "sum(" ++ name (m.parts.headD "") ++ ")"
    let expr := (special m).getD <| if m.op == "avg" then
        -- DuckDB's two-place DECIMAL AVG converts the integer cents
        -- accumulator to DOUBLE and scales the denominator. Dividing a
        -- converted decimal sum directly introduces an extra rounding.
        let den := "sum(" ++ name (m.parts.getLast?.getD "") ++ ")"
        if m.huge then "(" ++ total ++ " / nullif(" ++ den ++ ",0))"
        else "(CAST(" ++ total ++ " * 100 AS HUGEINT) / nullif(" ++ den ++ " * 100,0))"
      else if m.op == "sum" then
        if m.huge then "CAST(" ++ total ++ " AS HUGEINT)" else total
      else "CAST(coalesce(" ++ total ++ ",0) AS BIGINT)"
    let label := if unnamed then " AS \"" ++ m.call.replace "\"" "\"\"" ++ "\"" else ""
    rewritten := sql.replace m.call (expr ++ label) :: rewritten
  return (s.i,"SELECT " ++ csv rewritten.reverse ++ " FROM @state" ++ s.tailSql)

end Temporal
end SummonDB.Portfolio.Fold
