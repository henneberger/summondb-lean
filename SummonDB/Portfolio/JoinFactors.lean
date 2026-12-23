import SummonDB.Portfolio.Fold
import SummonDB.Portfolio.Algebra.Decomposition

/-!
Extract independent inner equijoin subgraphs. Each producer is a bag
projection compressed as (file, boundary values, multiplicity). All
predicates other than internal key equalities run on the residual side.
Every column used there is a boundary value, even under OR and NOT.
-/
namespace SummonDB.Portfolio.Fold
namespace JoinFactors
open Lean SummonDB.Portfolio.Algebra

private def get (j : Json) (k : String) := (j.getObjVal? k).toOption.getD Json.null
private def txt (j : Json) (k : String) := (get j k).getStr?.toOption.getD ""
private def items (j : Json) (k : String) := ((get j k).getArr?.toOption.getD #[]).toList
private def args (j : Json) := (items j "arguments").map (get · "expression")
private def ident (s : String) :=
  !s.isEmpty && !s.toLower.startsWith "__factor" &&
    s.toList.all (fun c => c.isAlphanum || c == '_')

-- Pairs are (alias, table). Synthetic schemas require qualified references.
private abbrev Env := List (String × String)
private partial def sources (j : Json) : Option (Env × List Json) := do
  guard (get j "sample" == .null && (items j "column_name_alias").isEmpty)
  match txt j "type" with
  | "BASE_TABLE" =>
    let t := txt j "table_name"
    let a := if txt j "alias" == "" then t else txt j "alias"
    guard (ident t && ident a && txt j "schema_name" == "" && txt j "catalog_name" == "" &&
           get j "at_clause" == .null)
    return ([(a,t)],[])
  | "JOIN" =>
    guard (txt j "join_type" == "INNER" && ["REGULAR","CROSS"].contains (txt j "ref_type") &&
      txt j "alias" == "" && (items j "using_columns").isEmpty)
    let (l,p) ← sources (get j "left")
    let (r,q) ← sources (get j "right")
    return (l ++ r, p ++ q ++ [get j "condition"])
  | _ => none

private def tpch := [("l","lineitem"),("o","orders"),("c","customer"),("p","part"),
  ("s","supplier"),("ps","partsupp"),("n","nation"),("r","region")]

private def col (env : Env) (j : Json) : Option String := do
  guard (txt j "type" == "COLUMN_REF")
  let (a,k) ← match items j "column_names" with
    | [.str a,.str k] => some (a,k)
    | [.str k] => do
      guard (env.all (fun (_,t) => (tpch.map Prod.snd).contains t))
      let t ← tpch.lookup (cut k "_").1
      let [(a,_)] := env.filter (·.2 == t) | none
      pure (a,k)
    | _ => none
  guard ((env.lookup a).isSome && ident k && k != "filename")
  return a ++ "." ++ k

private def ordinary (j : Json) :=
  txt j "schema" == "" && txt j "catalog" == "" && get j "distinct" == .bool false &&
  get j "filter" == .null && get j "export_state" == .bool false &&
  (items (get j "order_bys") "orders").isEmpty

private def token (k : String) := "@" ++ k ++ "@"

-- Tokens stand for bound columns only. A literal cannot contain a token.
private partial def expr (env : Env) (j : Json) : Option String := do
  let go := expr env
  let t := txt j "type"
  let cs := items j "children"
  match txt j "class" with
  | "COLUMN_REF" => return token (← col env j)
  | "CONSTANT" =>
    let lit := get j "literal"
    let .str s := get lit "text" | none
    if txt lit "kind" == "STRING" then
      guard (!s.contains '@')
      return "'" ++ s.replace "'" "''" ++ "'"
    guard (["INTEGER","DECIMAL"].contains (txt lit "kind") &&
      (s.splitOn ".").all (fun n => n.toNat?.isSome))
    return s
  | "CAST" =>
    guard (txt (get j "type_expr") "type_name" == "date" && get j "try_cast" == .bool false &&
      txt (get j "child") "class" == "CONSTANT")
    return "CAST(" ++ (← go (get j "child")) ++ " AS DATE)"
  | "CONJUNCTION" =>
    guard (["CONJUNCTION_AND","CONJUNCTION_OR"].contains t)
    let op := if t == "CONJUNCTION_AND" then " AND " else " OR "
    return "(" ++ String.intercalate op (← cs.mapM go) ++ ")"
  | "COMPARISON" =>
    let op ← [("COMPARE_EQUAL","="),("COMPARE_NOTEQUAL","!="),("COMPARE_LESSTHAN","<"),
      ("COMPARE_LESSTHANOREQUALTO","<="),("COMPARE_GREATERTHAN",">"),
      ("COMPARE_GREATERTHANOREQUALTO",">=")].lookup t
    return "(" ++ (← go (get j "left")) ++ " " ++ op ++ " " ++ (← go (get j "right")) ++ ")"
  | "FUNCTION" =>
    let op := txt j "function_name"
    guard (ordinary j && ["+","-","*","~~","!~~"].contains op && get j "is_operator" == .bool true)
    let [a,b] := args j | none
    return "(" ++ (← go a) ++ " " ++ op ++ " " ++ (← go b) ++ ")"
  | "BETWEEN" =>
    guard (t == "COMPARE_BETWEEN")
    return "(" ++ (← go (get j "input")) ++ " BETWEEN " ++ (← go (get j "lower")) ++
      " AND " ++ (← go (get j "upper")) ++ ")"
  | "OPERATOR" =>
    if t == "COMPARE_IN" then
      let a :: vs := cs | none
      return "(" ++ (← go a) ++ " IN (" ++ csv (← vs.mapM go) ++ "))"
    let [a] := cs | none
    let x ← go a
    match t with
    | "OPERATOR_NOT" => return "(NOT " ++ x ++ ")"
    | "OPERATOR_IS_NULL" => return "(" ++ x ++ " IS NULL)"
    | "OPERATOR_IS_NOT_NULL" => return "(" ++ x ++ " IS NOT NULL)"
    | _ => none
  | _ => none

private def refs (sql : String) : List String :=
  (sql.splitOn "@").zipIdx.filterMap fun (s,i) => if i%2 == 1 then some s else none

private def owner (k : String) := (cut k ".").1

private def project (n : String) (env : Env) (j : Json) (typ : String) : Option (String × String × Bool) := do
  let alias := txt j "alias"
  guard (alias == "" || ident alias)
  if let some k := col env j then
    return (token k, if alias == "" then (cut k ".").2 else alias, false)
  guard (txt j "class" == "FUNCTION" && ordinary j)
  let op := txt j "function_name"
  let xs := args j
  let mut name := alias
  if name.isEmpty then
    if xs.isEmpty then name := op ++ "()"
    else
      let [arg] := xs | none
      let _ ← col env arg
      let parts ← (items arg "column_names").mapM (fun p => p.getStr?.toOption)
      name := op ++ "(" ++ String.intercalate "." parts ++ ")"
  if op == "count_star" && xs.isEmpty && typ == "BIGINT" then
    return ("coalesce(sum(" ++ n ++ "),0)::BIGINT",name,true)
  let [arg] := xs | none
  let x ← expr env arg
  if op == "count" && typ == "BIGINT" then
    return ("coalesce(sum(CASE WHEN " ++ x ++ " IS NULL THEN 0 ELSE " ++ n ++ " END),0)::BIGINT",name,true)
  guard (op == "sum")
  if typ == "HUGEINT" then return ("sum((" ++ x ++ ")::HUGEINT * " ++ n ++ ")",name,true)
  guard (typ.startsWith "DECIMAL(38,")
  return ("sum((" ++ x ++ ") * " ++ n ++ "::DECIMAL(19,0))",name,true)

private partial def conjuncts (j : Json) : List Json :=
  if j == .null then [] else if txt j "type" == "CONJUNCTION_AND" then
    (items j "children").flatMap conjuncts else [j]

private def whereSql (xs : List String) :=
  if xs.isEmpty then "" else " WHERE " ++ String.intercalate " AND " xs

private def attach (env : Env) (t : String) := (env.lookup t).getD "" ++ " AS " ++ t

private def render (attrs : List String) (sql : String) :=
  (refs sql).eraseDups.foldl (fun s k =>
    let i := attrs.idxOf k
    s.replace (token k) (if i < attrs.length then s!"__factor.__factor_key{i}" else k)) sql

-- A closed expression on one side of an inner join can be summed
-- before the join. Its residual scales only by the OTHER side's count.
private structure Partial where
  call : String
  op : String
  arg : String
  integerSum : Bool

private def applicable (vs : List String) (ps : List Partial) :=
  ps.filter fun p => !(refs p.arg).isEmpty && (refs p.arg).all (fun k => vs.contains (owner k))

private def foldSelect (sel who : String) (ps : List Partial) (other := "") :=
  ps.zipIdx.foldl (fun sql (p,j) =>
    let field := s!"{who}.__measure{j}" ++ (if p.integerSum then "::HUGEINT" else "")
    let value := if other == "" then field else
      field ++ " * " ++ other ++ ".__factor_count" ++ (if p.op == "count" then "::HUGEINT" else "")
    let final := if p.op == "count" then "coalesce(sum(" ++ value ++ "),0)::BIGINT"
                 else "sum(" ++ value ++ ")"
    sql.replace p.call final) sel

private def make (env : Env) (terms : List (String × Bool)) (sel tailSql : String)
    (i : Nat) (component : List String) (ps : List Partial := []) : Option Candidate := do
  -- Stable table order canonicalizes aliases across unrelated roots.
  let table := fun a => (env.lookup a).getD ""
  let vs := component.mergeSort fun a b => decide (table a < table b) || (table a == table b && decide (a ≤ b))
  let f :: rest := vs | none
  let rel := fun a => s!"__factor_input{vs.idxOf a}"
  let canon := fun k => rel (owner k) ++ "." ++ (cut k ".").2
  let (inside,outside) := terms.partition fun (s,eq) => eq && (refs s).all (fun k => vs.contains (owner k))
  let residual := (env.map Prod.fst).filter (!vs.contains ·)
  let tailPart := whereSql (outside.map Prod.fst) ++ tailSql
  let sel := foldSelect sel "__factor" ps
  let measures := ps.zipIdx.map fun (p,j) =>
    let arg := (refs p.arg).foldl (fun s k => s.replace (token k) (canon k)) p.arg
    -- DuckDB serializes HUGEINT to Parquet as DOUBLE. Preserve the
    -- exact integral payload and restore the type before recombination.
    let storage := if p.integerSum then "::DECIMAL(38,0)" else ""
    s!"{p.op}({arg}){storage} AS __measure{j}"
  let attrs := ((refs (sel ++ tailPart)).filter (fun k => vs.contains (owner k))).eraseDups.mergeSort
    (fun a b => decide (canon a ≤ canon b))
  guard (!attrs.isEmpty)
  let cols := attrs.zipIdx.map fun (k,j) => s!"{canon k} AS __factor_key{j}"
  let src := csv (("@unit AS " ++ rel f) :: rest.map (fun a => table a ++ " AS " ++ rel a))
  let predicates := (inside.map fun t =>
    "(" ++ String.intercalate " = " ((refs t.1).map canon).mergeSort ++ ")").mergeSort
  let build := "SELECT " ++ csv ([rel f ++ ".filename AS filename"] ++ cols ++ measures ++ ["count(*) AS __factor_count"]) ++
    " FROM " ++ src ++ whereSql predicates ++ group ((List.range (attrs.length + 1)).map (fun j => toString (j+1)))
  let sql := "SELECT " ++ render attrs sel ++ " FROM " ++ csv ("@state AS __factor" :: residual.map (attach env)) ++
      render attrs tailPart
  let edgeKey := fun k => (vs.idxOf (owner k),(cut k ".").2)
  let edges := inside.filterMap fun (s,_) => do
    let [l,r] := refs s | none
    return (edgeKey l,edgeKey r)
  return {edges, fact := table f, deps := rest.map table, keys := attrs.map (fun k => (cut k ".").2), build,
          readers := [(i,sql)]}

private def tailPart (n : Json) (names : List String) : Option String := do
  let mut suffixSql := ""
  for m in items n "modifiers" do
    match txt m "type" with
    | "ORDER_MODIFIER" =>
      let mut os := #[]
      for o in items m "orders" do
        let e := get o "expression"
        let [.str k] := items e "column_names" | none
        guard (txt e "type" == "COLUMN_REF" && names.contains k && txt o "null_order" == "ORDER_DEFAULT")
        let dir ← [("DESCENDING"," DESC"),("ASCENDING"," ASC"),("ORDER_DEFAULT","")].lookup (txt o "type")
        os := os.push (k ++ dir)
      suffixSql := suffixSql ++ " ORDER BY " ++ csv os.toList
    | "LIMIT_MODIFIER" =>
      let lit := get (get m "limit") "literal"
      guard (get m "offset" == .null && txt m "limit_type" == "ROW_COUNT" && txt lit "kind" == "INTEGER")
      let k ← (txt lit "text").toNat?
      suffixSql := suffixSql ++ s!" LIMIT {k}"
    | _ => none
  return suffixSql

private structure Parsed where
  env : Env
  terms : List (String × Bool)
  sel : String
  tailSql : String
  graph : List (List String)
  allEdges : List (List String)
  partials : List Partial

private def parse (q : Query) (weight : String) : Option Parsed := do
  let [stmt] := items q.ast "statements" | none
  let n := get stmt "node"
  guard (txt n "type" == "SELECT_NODE" && (items (get n "cte_map") "map").isEmpty &&
    txt n "aggregate_handling" == "STANDARD_HANDLING" && get n "having" == .null &&
    get n "qualify" == .null && get n "sample" == .null)
  let (env,joins) ← sources (get n "from_table")
  let vs := env.map Prod.fst
  guard (vs.length >= 2 && (vs.map String.toLower).eraseDups.length == vs.length)
  let fields := items n "select_list"
  guard (fields.length == q.types.length)
  let projected ← (fields.zip q.types).mapM fun (p,t) => project weight env p t
  guard (projected.any (·.2.2))
  let names := projected.map (·.2.1)
  guard ((names.map String.toLower).eraseDups.length == names.length)
  let sel := csv (projected.map fun (s,name,_) => s ++ " AS \"" ++ name ++ "\"")
  let groups ← (items n "group_expressions").mapM (col env)
  let sets := items n "group_sets"
  guard (if groups.isEmpty then sets.isEmpty else sets == [toJson (List.range groups.length)])
  guard (projected.all fun (s,_,agg) => agg || (groups.map token).contains s)
  let tailSql := group (groups.map token) ++ (← tailPart n names)
  let mut terms := #[]
  let mut edges := #[]
  for p in (get n "where_clause" :: joins).flatMap conjuncts do
    let s ← expr env p
    let eq := txt p "type" == "COMPARE_EQUAL" && (col env (get p "left")).isSome &&
      (col env (get p "right")).isSome
    terms := terms.push (s,eq && ((refs s).map owner).eraseDups.length == 2)
    let edge := ((refs s).map owner).eraseDups
    if edge.length > 1 then edges := edges.push (edge,eq)
  let graph := (edges.toList.filter Prod.snd).map Prod.fst
  guard ((residualComponents vs graph []).length == 1)
  let allEdges := edges.toList.map Prod.fst
  let partials := (fields.zip (projected.zip q.types)).filterMap fun (p,(call,_,_),typ) => do
    let op := txt p "function_name"
    guard (op == "sum" || op == "count")
    let [arg] := args p | none
    return Partial.mk call op (← expr env arg) (typ == "HUGEINT")
  return ⟨env,terms.toList,sel,tailSql,graph,allEdges,partials⟩

private def extract (q : Query) (i : Nat) : Option (List Candidate) := do
  let ⟨env,terms,sel,tailSql,graph,allEdges,ps⟩ ← parse q "__factor.__factor_count"
  let vs := env.map Prod.fst
  -- Enumerate every possible separating width for small graphs. Keep
  -- planning polynomial on larger joins, still considering every edge.
  let cuts := separators (if vs.length ≤ 8 then vs.length - 2 else 2) vs allEdges
  let parts := (cuts.flatMap (residualComponents vs allEdges)).filter fun part =>
    (residualComponents part (graph.filter fun edge => edge.all part.contains) []).length == 1
  -- A three-way chain can also detach an adjacent pair. Its only
  -- separator leaves two singleton components, so offer each edge too.
  let pairs := if vs.length >= 3 then graph.map (fun e => vs.filter e.contains) else []
  let components := (vs.map (fun v => [v]) ++ parts ++ pairs).eraseDups
  return components.flatMap fun vs =>
    let localParts := applicable vs ps
    let variants := if localParts.isEmpty then [[]] else [[],localParts]
    variants.filterMap fun parts => make env terms sel tailSql i vs parts

-- Match each input by its full canonical program. SQL is rendered directly
-- from the original AST, even when the aliases differ between consumers.
def combine (q : Query) (a b : Candidate) (i : Nat) : Option String := do
  guard (a.deps.isEmpty && b.deps.isEmpty && a.fact != b.fact &&
    a.readers.any (·.1 == i) && b.readers.any (·.1 == i))
  let weight := "(__factor.__factor_count::HUGEINT * __other.__factor_count::HUGEINT)"
  let ⟨env,terms,sel,tailSql,_,_,ps⟩ ← parse q weight
  let [(x,_)] := env.filter (·.2 == a.fact) | none
  let [(y,_)] := env.filter (·.2 == b.fact) | none
  let left := if (a.build.splitOn " AS __measure").length > 1 then applicable [x] ps else []
  let right := if (b.build.splitOn " AS __measure").length > 1 then applicable [y] ps else []
  let l ← make env terms sel tailSql i [x] left
  let r ← make env terms sel tailSql i [y] right
  let sel := foldSelect (foldSelect sel "__factor" left "__other") "__other" right "__factor"
  guard (l.build == a.build && r.build == b.build)
  let rest := (env.map Prod.fst).filter (fun t => t != x && t != y)
  guard (!rest.any (fun t => t.toLower == "__other"))
  let src := csv ("@state AS __factor" :: "@other AS __other" :: rest.map (attach env))
  let rewrite := fun (sql : String) =>
    (refs sql).eraseDups.foldl (fun s k =>
      let (t,colName) := cut k "."
      let value := if t == x then s!"__factor.__factor_key{l.keys.idxOf colName}"
        else if t == y then s!"__other.__factor_key{r.keys.idxOf colName}" else k
      s.replace (token k) value) sql
  return "SELECT " ++ rewrite sel ++ " FROM " ++ src ++ rewrite (whereSql (terms.map Prod.fst) ++ tailSql)

def plans (qs : List Query) : List Candidate :=
  qs.zipIdx.flatMap fun (q,i) => (extract q i).getD []

end JoinFactors

def joinFactors (qs : List Query) (joint : Bool) : List Candidate := Id.run do
  let plans := JoinFactors.plans qs
  if !joint then return plans
  let mut out : Array Candidate := #[]
  for c in plans do
    if let some i := out.findIdx? (fun d => d.fact == c.fact && d.deps == c.deps && d.build == c.build) then
      out := out.modify i fun d => {d with readers := (d.readers ++ c.readers).eraseDups}
    else out := out.push c
  return out.toList

end SummonDB.Portfolio.Fold
