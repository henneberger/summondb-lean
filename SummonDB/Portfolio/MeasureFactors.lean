import SummonDB.Portfolio.Temporal

/-! Share exact partial aggregates between direct scans of the same
TPC-H table. A fixed conjunct is part of the producer identity. A lifted
conjunct is evaluated only after retaining the columns it references. -/
namespace SummonDB.Portfolio.Fold.MeasureFactors
open Lean Temporal

private structure Term where
  sql : String
  keys : List String
  deriving BEq, Inhabited

private structure Complement where
  call : String
  x : String
  y : String
  product : String
  deriving Inhabited

-- Match x * (1 - y) only after checking exact arithmetic. The schema
-- columns are DECIMAL(15,2) and both original and reconstructed outputs
-- have four fractional places. Do not distribute over floating point.
private def complement (p : Json) (typ : String) (m : Agg) : Option Complement := do
  guard (typ == "DECIMAL(38,4)" && m.op == "sum")
  let [mul] := args p | none
  guard (txt mul "function_name" == "*")
  let [a,sub] := args mul | none
  guard (txt sub "function_name" == "-")
  let [one,b] := args sub | none
  let lit := field one "literal"
  guard (txt lit "kind" == "INTEGER" && txt lit "text" == "1")
  let x ← col a
  let y ← col b
  guard (decimalColumns.contains x && decimalColumns.contains y)
  return ⟨m.call,x,y,s!"sum(({x} * {y}))"⟩

private structure Site where
  consumer : Consumer
  dimensions : List String
  whereTerms : List Term
  afterWhere : String
  complements : List Complement
  deriving Inhabited

-- The renderer wraps comparison, IN and BETWEEN operands. Extract at
-- the outer AND only. Exclude delimiters in string literals before using
-- the catalogue renderer so an OR subtree or BETWEEN never gets split.
private partial def safeLiteral (j : Json) : Bool :=
  match j with
  | .arr xs => xs.all safeLiteral
  | .obj m =>
    if txt j "class" == "CONSTANT" then
      (txt (field j "literal") "text").toList.all fun c =>
        c.isAlphanum || [' ','.','-','_','#'].contains c
    else m.fold (fun ok _ v => ok && safeLiteral v) true
  | _ => true

private def terms (j : Json) (tailSql : String) : Option (List Term × String) := do
  if j == .null then return ([],tailSql)
  guard (safeLiteral j && tailSql.startsWith " WHERE (")
  let (body,tail) ← balanced (tailSql.drop 8)
  guard (tail.isEmpty || tail.startsWith " GROUP BY ")
  if txt j "type" != "CONJUNCTION_AND" then
    return ([⟨"(" ++ body ++ ")",← refs j⟩],tail)
  let mut pending := body
  let mut out := []
  for (child,i) in (items j "children").zipIdx do
    if i > 0 then
      guard (pending.startsWith " AND ")
      pending := pending.drop 5
    guard (pending.startsWith "(")
    let (sql,rest) ← balanced (pending.drop 1)
    out := Term.mk ("(" ++ sql ++ ")") (← refs child) :: out
    pending := rest
  guard pending.isEmpty
  return (out.reverse,tail)

private def site (q : Query) (i : Nat) : Option Site := do
  let consumer ← parseAggregate q i true
  let n ← root q true
  let (whereTerms,afterWhere) ← terms (field n "where_clause") consumer.tailSql
  let projections := items n "select_list"
  -- Reject alias references in WHERE. The source column must be
  -- available independently of the final projection.
  let filterKeys := whereTerms.flatMap Term.keys
  let mut complements := []
  for ((p,t),measurement) in (projections.zip q.types).zip consumer.measures do
    let alias := txt p "alias"
    guard (!alias.startsWith "__measure" && (!filterKeys.contains alias || col p == some alias))
    if let some (m,_) := measurement then
      if !knownCatalog consumer.fact then continue
      if let some factor := complement p t m then complements := factor :: complements
  return ⟨consumer,projections.filterMap col,whereTerms,afterWhere,complements⟩

private def whereSql (xs : List Term) :=
  if xs.isEmpty then "" else " WHERE " ++ String.intercalate " AND " (xs.map Term.sql)

private def remaining (s : Site) (fixed : List Term) :=
  s.whereTerms.filter (fun t => !fixed.contains t)

-- A complement and its product must count exactly the same rows.
-- With y retained, drop NULL y at merge time. Otherwise apply the
-- validity mask to the numerator before the per-file grouping.
private def valid (keys : List String) (c : Complement) :=
  s!"sum({c.x})" ++ if keys.contains c.y then "" else s!" FILTER (WHERE {c.y} IS NOT NULL)"

private def substitute (keys parts : List String) (factors : List Complement) (m : Agg) : Option String := do
  let c ← factors.find? (·.call == m.call)
  let x := parts.idxOf (valid keys c)
  let xy := parts.idxOf c.product
  let mask := if keys.contains c.y then s!" FILTER (WHERE {c.y} IS NOT NULL)" else ""
  return s!"(sum(__measure{x}){mask} - sum(__measure{xy}))"

private def combine (sites : List Site) (fixed : List Term) : Candidate := Id.run do
  let raw := (sites.flatMap fun s =>
    s.dimensions ++ (remaining s fixed).flatMap Term.keys).eraseDups
  let mut names := raw
  let mut exprs := raw
  let dates := (sites.map (·.consumer.date)).eraseDups.filter (· != "")
  for d in dates do
    if raw.contains d then continue
    let sameDay := sites.filter fun s => s.consumer.date == d
    let level := sameDay.foldl (fun grain s => max grain s.consumer.grain) 0
    let unit := ["year","month","day"][level]!
    let key := if level == 2 then d else s!"date_trunc('{unit}', {d})::DATE AS {d}"
    names := (if level == 2 then d else "bucket_" ++ unit) :: names
    exprs := key :: exprs
  let measures := sites.flatMap fun s => s.consumer.measures.filterMap (fun m => m.map Prod.fst)
  let base := measures.flatMap (·.parts)
  -- Only introduce the difference when another consumer already needs
  -- the product. Otherwise storing the original SUM is just as compact.
  let factors := (sites.flatMap (·.complements)).filter fun c => base.contains c.product
  let parts := (measures.flatMap fun m =>
    match factors.find? (·.call == m.call) with
    | some c => [valid raw c,c.product]
    | none => m.parts).eraseDups.mergeSort
  let cols := parts.zipIdx.map fun (e,i) => e ++ s!" AS __measure{i}"
  let keys := "filename" :: exprs.mergeSort
  let positions := (List.range keys.length).map fun i => toString (i+1)
  let build := "SELECT " ++ csv (keys ++ cols) ++ " FROM @unit" ++ whereSql fixed ++ group positions
  let readers := sites.map fun s =>
    let tailSql := whereSql (remaining s fixed) ++ s.afterWhere
    reader parts {s.consumer with tailSql} "__measure" (substitute raw parts factors)
  return {fact := sites[0]!.consumer.fact, deps := [], keys := names.mergeSort, build, readers}

private def variants (ss : List Site) : List Candidate :=
  let first := ss[0]!
  let fixed := first.whereTerms.eraseDups.filter fun t => ss.all (fun s => s.whereTerms.contains t)
  let common := fixed.mergeSort fun a b => decide (a.sql ≤ b.sql)
  let general := combine ss []
  if fixed.isEmpty then [general] else [general,combine ss common]

def plans (qs : List Query) (joint : Bool) : List Candidate := Id.run do
  let sites := qs.zipIdx.filterMap fun (q,i) => site q i
  let mut out := sites.map fun s => combine [s] []
  if !joint then return out
  for fact in (sites.map (·.consumer.fact)).eraseDups do
    let family := sites.filter (·.consumer.fact == fact)
    if family.length < 2 then continue
    out := out ++ variants family
    -- Pair eligibility must be independent of observation order.
    if family.length > 2 then
      let mut more := #[]
      for (s,i) in family.zipIdx do
        for t in family.drop (i+1) do
          more := more ++ (variants [s,t]).toArray
      out := out ++ more.toList
  return out

-- Shared expression, independent grains. Joining the dimensions into one
-- GROUP BY can approach the input cardinality. Instead compute the common
-- decimal product once per fact row, then reduce each branch separately.
private partial def inputs (j : Json) : List String :=
  if let some k := col j then [k] else (args j).flatMap inputs

private def splitGrains (qs : List Query) (a b : Site) : Option Candidate := do
  guard (a.consumer.fact == b.consumer.fact)
  let left := combine [a] []
  let right := combine [b] []
  guard (!left.keys.all right.keys.contains && !right.keys.all left.keys.contains)
  let terms := b.consumer.measures.flatMap fun m =>
    ((m.map Prod.fst).map Agg.parts).getD []
  let c ← a.complements.find? fun t => terms.contains t.product
  let columns ← [a,b].mapM fun s => do
    let n ← root qs[s.consumer.i]! true
    return (items n "select_list").flatMap inputs ++ s.whereTerms.flatMap Term.keys
  let projection := csv ("filename" :: columns.flatten.eraseDups.mergeSort)
  let source := s!"WITH shared_rows AS MATERIALIZED (SELECT {projection}, {c.x} * {c.y} AS __product FROM @unit) "
  let l := (left.build.replace "@unit" "shared_rows").replace c.call s!"sum(({c.x} - __product))"
  let r := ((right.build.replace "@unit" "shared_rows").replace c.product "sum(__product)").replace "__measure" "__measureB"
  let build := source ++ "SELECT 0 AS __branch,* FROM (" ++ l ++ ") UNION ALL BY NAME " ++
    "SELECT 1 AS __branch,* FROM (" ++ r ++ ")"
  let readers := left.readers.map (fun (i,sql) =>
    (i,sql.replace "@state" "(FROM @state WHERE __branch=0)")) ++
    right.readers.map (fun (i,sql) =>
    (i,(sql.replace "@state" "(FROM @state WHERE __branch=1)").replace "__measure" "__measureB"))
  let grains := [left,right].map fun p => (p.keys,(p.build.splitOn " AS __measure").length - 1)
  return {fact := left.fact, deps := [], build, readers, grains, keys := (left.keys ++ right.keys).eraseDups}

def separateGrains (qs : List Query) : List Candidate := Id.run do
  let sites := qs.zipIdx.filterMap fun (q,i) => site q i
  let mut out := #[]
  for a in sites do
    if a.complements.isEmpty then continue
    for b in sites do
      if let some plan := splitGrains qs a b then out := out.push plan
  return out.toList

end SummonDB.Portfolio.Fold.MeasureFactors

namespace SummonDB.Portfolio.Fold

def measureFactors (qs : List Query) (joint : Bool) : List Candidate :=
  MeasureFactors.plans qs joint

end SummonDB.Portfolio.Fold
