import SummonDB.Portfolio.Lookup

/-! Parameter-independent join supports for the pinned DuckDB TPC-H
catalogue. The build side never incorporates this pass's bindings. All
dimension joins preserve multiplicities. A whole-table witness is used for
membership and anti-join results since any occurrence may change a match. -/

namespace SummonDB.Portfolio.Fold

private def patterns : List (String × String) :=
  ["special","pending","unusual","express"].flatMap fun a =>
    ["requests","accounts","packages","deposits"].map fun b => (a,b)

-- Count valid right rows once and subtract exclusions. A row may be
-- excluded by multiple patterns. Keep one row per key even when all its
-- comments are NULL, so this is also an unfiltered existence index.
private def exclusionBuild : String :=
  let measures := patterns.zipIdx.map fun ((a,b),i) =>
    -- DuckDB's CASE restricts LIKE evaluation to the smaller selection.
    s!"count(CASE WHEN contains(o_comment,'{a}') THEN CASE WHEN o_comment LIKE '%{a}%{b}%' THEN o_orderkey END END) AS excluded{i}"
  "SELECT o_custkey, count(o_orderkey) FILTER (WHERE o_comment IS NOT NULL) AS valid_orders, " ++
  csv measures ++ " FROM @unit GROUP BY o_custkey ORDER BY o_custkey"

private def exclusions (c : Candidate) : Option Candidate := do
  let (a,b) := cut c.build "o_comment !~~ '"
  let (pat,endSql) := cut b "'"
  guard (!a.isEmpty && endSql.startsWith ") AS matches")
  let k ← patterns.findIdx? (fun (x,y) => pat == s!"%{x}%{y}%")
  let readers := c.readers.map fun (i,r) =>
    (i,r.replace "matches" s!"(valid_orders - excluded{k})")
  return {c with build := exclusionBuild, readers}

private def words := ["special","pending","unusual","express","requests","accounts","packages","deposits"]

-- For any supported pair of distinct words, comments containing fewer
-- than two dictionary words cannot match. Collapse those rows per key.
-- Keep exact text and multiplicity for possible matches. Every key still
-- survives for anti-join consumers, including all-NULL comment groups.
private def sparseBuild : String :=
  let flags := words.map fun w => s!"contains(o_comment,'{w}')::INT"
  "SELECT o_custkey, CASE WHEN (" ++ String.intercalate " + " flags ++
    ") >= 2 THEN o_comment END AS detail, " ++
    "count(o_orderkey) FILTER (WHERE o_comment IS NOT NULL) AS valid_orders " ++
    "FROM @unit GROUP BY 1, 2 ORDER BY 1"

def sparseComments (qs : List Query) : List Candidate :=
  (lookups qs true).filterMap fun c => do
    let (_,rhs) := cut c.build "o_comment !~~ '"
    let (pattern,tail) := cut rhs "'"
    let ["",a,b,""] := pattern.splitOn "%" | none
    guard (a != b && words.contains a && words.contains b && tail.startsWith ") AS matches")
    let readers := c.readers.map fun (i,r) =>
      (i,r.replace "matches" s!"(CASE WHEN detail LIKE '{pattern}' THEN 0 ELSE valid_orders END)")
    return {c with build := sparseBuild, readers}

-- The average includes customers with orders, so leave that scan intact.
-- The expensive anti join needs only a histogram of balances per prefix.
-- Multiplicities preserve repeated customers and repeated balances.
private def antiBalances (sql : String) : Option String := do
  let phone := "\"substring\"(c_phone, 1, 2)"
  let start := "SELECT cntrycode, count_star() AS numcust, sum(c_acctbal) AS totacctbal FROM (SELECT " ++
    phone ++ " AS cntrycode, c_acctbal FROM customer WHERE ((" ++ phone ++ " IN ("
  let stop := " AND (NOT EXISTS(SELECT * FROM orders WHERE (o_custkey = c_custkey))))) AS custsale GROUP BY cntrycode ORDER BY cntrycode"
  guard (sql.startsWith start && sql.endsWith stop)
  let pred := (sql.drop start.length).dropRight stop.length
  guard ((pred.splitOn " AND (c_acctbal > (SELECT avg(c_acctbal) FROM customer WHERE ").length == 2)
  return "SELECT cntrycode, sum(copies)::BIGINT AS numcust, sum(c_acctbal * copies) AS totacctbal " ++
    "FROM @state WHERE (cntrycode IN (" ++ pred ++ " GROUP BY cntrycode ORDER BY cntrycode"

private def balances : String :=
  "SELECT substring(c_phone,1,2) AS cntrycode, c_acctbal, count(*) AS copies FROM @unit " ++
  "WHERE NOT EXISTS (SELECT * FROM orders WHERE o_custkey=c_custkey) " ++
  "GROUP BY cntrycode,c_acctbal ORDER BY cntrycode,c_acctbal"

-- Factor out the supplier/nation equijoin. Region and nation predicates
-- stay in the residual, including the correlated MIN for the cheapest part.
private def suppliers (address : Bool) : String :=
  "SELECT s_suppkey, n_name, n_regionkey" ++ (if address then ", s_name, s_address" else "") ++
  " FROM @unit, nation WHERE s_nationkey=n_nationkey ORDER BY n_name,s_suppkey"

private def minSupply (sql : String) : Option String := do
  let old := "SELECT min(ps_supplycost) FROM partsupp , supplier , nation , region WHERE ((p_partkey = ps_partkey) AND (s_suppkey = ps_suppkey) AND (s_nationkey = n_nationkey) AND "
  guard ((sql.splitOn old).length == 2)
  return sql.replace old
    "SELECT min(ps_supplycost) FROM partsupp , @state , region WHERE ((p_partkey = ps_partkey) AND (s_suppkey = ps_suppkey) AND "

-- Sum exact decimals once by part. The grand total is the sum of those
-- partials, including SQL NULL semantics on an empty input.
private def inventory (q : Query) : Option String := do
  let v := "sum((ps_supplycost * ps_availqty))"
  let fromSql := " FROM partsupp , supplier , nation WHERE ((ps_suppkey = s_suppkey) AND (s_nationkey = n_nationkey) AND (n_name = "
  let start := "SELECT ps_partkey, " ++ v ++ " AS \"value\"" ++ fromSql
  guard (q.canonical.startsWith start && q.types.getLast? == some "DECIMAL(38,2)")
  let (country,tailSql) := cut (q.canonical.drop start.length) (")) GROUP BY ps_partkey HAVING (" ++ v ++ " > (SELECT (" ++ v ++ " * ")
  let (scale,rest) := cut tailSql (")" ++ fromSql)
  guard (rest == country ++ ")))) ORDER BY \"value\" DESC" && !scale.isEmpty)
  return "WITH by_part AS MATERIALIZED (SELECT ps_partkey, " ++ v ++
    " AS \"value\" FROM partsupp, @state WHERE ps_suppkey=s_suppkey AND n_name=" ++ country ++
    " GROUP BY ps_partkey) SELECT * FROM by_part WHERE \"value\" > " ++
    "(SELECT sum(\"value\") * " ++ scale ++ " FROM by_part) ORDER BY \"value\" DESC"

-- The same minimum can be taken over the outer join partition when
-- the only extra restrictions refer to part, and the regions agree.
-- Keep every tie and exclude NULL costs just as equality to MIN does.
private def partitionMinimum (sql : String) : Option String := do
  let pre := "SELECT s_acctbal, s_name, n_name, p_partkey, p_mfgr, s_address, s_phone, s_comment FROM part , supplier , partsupp , nation , region WHERE ((p_partkey = ps_partkey) AND (s_suppkey = ps_suppkey) AND (p_size = "
  guard (sql.startsWith pre)
  let (size,body) := cut (sql.drop pre.length) ") AND (p_type ~~ '"
  guard (size.toNat?.isSome)
  let (pat,after) := cut body "') AND (s_nationkey = n_nationkey) AND (n_regionkey = r_regionkey) AND (r_name = '"
  guard (pat.startsWith "%" && (pat.drop 1).toList.all Char.isAlpha)
  let (region,rest) := cut after "') AND (ps_supplycost = (SELECT min(ps_supplycost) FROM partsupp , supplier , nation , region WHERE ((p_partkey = ps_partkey) AND (s_suppkey = ps_suppkey) AND (s_nationkey = n_nationkey) AND (n_regionkey = r_regionkey) AND (r_name = '"
  let order := " ORDER BY s_acctbal DESC, n_name, s_name, p_partkey LIMIT 100"
  guard (!region.isEmpty && region.toList.all (fun c => c.isAlpha || c == ' ') &&
    rest == region ++ "')))))" ++ order)
  let left := (cut sql " AND (ps_supplycost = (SELECT min(").1
  return left ++ ") QUALIFY ps_supplycost = min(ps_supplycost) OVER (PARTITION BY p_partkey)" ++ order

def immediate (q : Query) : Option String := do
  if let some sql := partitionMinimum q.canonical then return sql
  let sql ← inventory q
  return sql.replace "FROM partsupp, @state WHERE ps_suppkey=s_suppkey AND n_name="
    "FROM partsupp, supplier, nation WHERE ps_suppkey=s_suppkey AND s_nationkey=n_nationkey AND n_name="

private def addresses (sql : String) : Option String := do
  let start := "SELECT s_name, s_address FROM supplier , nation WHERE "
  let join := " AND (s_nationkey = n_nationkey) AND (n_name = "
  guard (sql.startsWith start && (sql.splitOn join).length == 2)
  return (sql.replace start "SELECT s_name, s_address FROM @state WHERE ").replace join " AND (n_name = "

private def complaints (sql : String) : Option String := do
  let sub := "SELECT s_suppkey FROM supplier WHERE (s_comment ~~ '%Customer%Complaints%')"
  guard ((sql.splitOn sub).length == 2)
  -- Keep NULL supplier keys because NOT IN uses three-valued logic.
  return sql.replace sub "SELECT s_suppkey FROM @state"

private def offer (joint : Bool) (fact : String) (deps keys : List String)
    (build : String) (readers : List (Nat × String)) : List Candidate :=
  let mk := fun rs => Candidate.mk fact deps build rs keys true [] []
  if readers.isEmpty then []
  else if joint then [mk readers] else readers.map fun r => mk [r]

-- Inventory needs nation membership, while the exclusion subquery must
-- also see suppliers with no matching nation, including null keys.
private def supplierProjection :=
  "SELECT filename, s_suppkey, n_name, (s_comment LIKE '%Customer%Complaints%') AS complaint " ++
  "FROM @unit LEFT JOIN nation ON s_nationkey=n_nationkey ORDER BY s_suppkey"

def isSupplierProjection (c : Candidate) := c.build == supplierProjection

def sharedSuppliers (qs : List Query) : List Candidate := Id.run do
  let byNation := qs.zipIdx.filterMap fun (q,i) => (inventory q).map (i,·)
  let excluded := qs.zipIdx.filterMap fun (q,i) => do
    let sql ← complaints q.canonical
    return (i,sql.replace "SELECT s_suppkey FROM @state" "SELECT s_suppkey FROM @state WHERE complaint")
  if byNation.isEmpty || excluded.isEmpty then return []
  -- Each supplier occurrence belongs to one visible source file. A nation
  -- change still invalidates every unit through the dependency pin.
  return [{fact := "supplier",deps := ["nation"],keys := ["s_suppkey","n_name","complaint"],
           build := supplierProjection,readers := byNation ++ excluded}]

def joinIndexes (qs : List Query) (joint : Bool) : List Candidate := Id.run do
  let consumers := fun (matchQuery : Query → Option String) =>
    qs.zipIdx.filterMap fun (q,i) => (matchQuery q).map fun sql => (i,sql)
  let narrow := consumers fun q => minSupply q.canonical <|> inventory q
  let wide := consumers fun q => addresses q.canonical
  let mut out := (lookups qs joint).filterMap exclusions
  out := out ++ offer joint "customer" ["orders"] ["cntrycode","c_acctbal"]
    balances (consumers fun q => antiBalances q.canonical)
  out := out ++ offer joint "supplier" [] ["s_suppkey"]
    "SELECT DISTINCT s_suppkey FROM @unit WHERE s_comment LIKE '%Customer%Complaints%'"
    (consumers fun q => complaints q.canonical)
  out := out ++ offer joint "supplier" ["nation"] ["n_name","s_suppkey"]
    (suppliers false) narrow
  if !wide.isEmpty then
    out := out ++ offer joint "supplier" ["nation"] ["n_name","s_suppkey","s_address"]
      (suppliers true) (if joint then narrow ++ wide else wide)
  return out

/-- Gated pattern matching measured roughly three direct histogram passes on
the SF1 orders fixture. This affects build and refresh charges only. -/
def joinBuildFactor (c : Candidate) : Nat :=
  if c.keys == ["o_custkey"] && c.build == exclusionBuild then 3 else 1

/-- The join supports can have very different residuals even when the
producer is shared. Count remaining table occurrences in canonical FROM
lists, plus the compressed-state scan. -/
def joinResidual (reader : String) (groups : Nat) (rows : String → Nat) : Nat :=
  let count := fun name => (reader.splitOn name).length - 1
  let tables := ["customer","part","partsupp","nation","region","lineitem","supplier","orders"]
  tables.foldl (fun n t =>
    let occurrences := count ("FROM " ++ t ++ " ") + count (" , " ++ t ++ " ") +
      count ("FROM (" ++ t ++ " ") + count ("FROM " ++ t ++ ",")
    n + occurrences * rows t) groups

/-- Cardinality, estimated compressed bytes per row, and maximum residual
work (input rows) over all supported consumers. Estimates guide admission
only. Publication uses actual compressed bytes. -/
def joinGroups (c : Candidate) (rows : String → Nat) : Option (Nat × Nat × Nat) := do
  let s := rows "supplier"
  let customers := rows "customer"
  let (n,w) ← match c.keys with
    | ["o_custkey"] => do
      if c.build == sparseBuild then pure (customers * 2 / 3 + rows "orders" / 20, 24)
      else
        guard (c.build == exclusionBuild)
        pure (customers * 2 / 3, 6)
    | ["cntrycode","c_acctbal"] => some (customers / 3, 6)
    | ["s_suppkey","n_name","complaint"] => some (s, 4)
    | ["s_suppkey"] => some (1 + s / 50, 5)
    | ["n_name","s_suppkey"] => some (s, 4)
    | ["n_name","s_suppkey","s_address"] => some (s, 32)
    | _ => none
  let residual := c.readers.foldl (fun acc (_,sql) =>
    max acc (joinResidual sql n rows)) 0
  return (n,w,residual)

end SummonDB.Portfolio.Fold
