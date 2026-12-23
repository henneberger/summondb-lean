import SummonDB.Portfolio.Rank

/-! Ranked partitions for DuckDB's TPC-H catalogue. The producer stores
all ties at the boundary. A reader can take a smaller limit over a union of
whole partitions, by `skip_complete_band`. Each build uses a full pin until
the caller can prove its groups complete across physical file boundaries.
A rejected match leaves the original route available. -/
namespace SummonDB.Portfolio.Fold
namespace PartitionRanks

private def limited (s : String) (cap : Nat) : Option Nat := do
  let n ← s.toNat?
  guard (n > 0 && n ≤ cap && s == toString n)
  return n

private def quoted (s : String) : Bool :=
  !s.isEmpty && s.toList.all fun c => c.isAlphanum || c == ' ' || c == '-'

private def tokens := ["TIN","NICKEL","BRASS","STEEL","COPPER"]

-- No token is a suffix of another. Match the actual LIKE suffix, including
-- for nonstandard p_type values, instead of assuming word boundaries.
#guard tokens.all fun a => tokens.all fun b => a == b || !a.endsWith b

private def supplierFields := "s_acctbal, s_name, n_name, p_partkey, p_mfgr, s_address, s_phone, s_comment"
private def supplierOrder := "s_acctbal DESC, n_name, s_name, p_partkey"

-- Materializing row IDs once makes late payload lookup one-to-one even
-- with repeated supplier keys and multiple matching nation/region rows.
private def supplierBuild :=
  let cases := tokens.map fun t => s!" WHEN ends_with(p_type,'{t}') THEN '{t}'"
  "WITH dims AS MATERIALIZED (SELECT row_number() OVER () AS sid, " ++
  "s_suppkey,s_acctbal,s_name,n_name,r_name,s_address,s_phone,s_comment " ++
  "FROM supplier JOIN nation ON s_nationkey=n_nationkey JOIN region ON n_regionkey=r_regionkey), " ++
  "minima AS (SELECT ps_partkey,sid FROM @unit JOIN dims ON ps_suppkey=s_suppkey " ++
  "QUALIFY ps_supplycost=min(ps_supplycost) OVER (PARTITION BY ps_partkey,r_name)), " ++
  "tagged AS (SELECT p_partkey,p_size,p_mfgr,CASE" ++ String.join cases ++
  " END AS material FROM part), " ++
  "best AS (SELECT p_partkey,p_size,p_mfgr,material,sid FROM minima " ++
  "JOIN tagged ON ps_partkey=p_partkey JOIN dims USING (sid) WHERE material IS NOT NULL " ++
  "QUALIFY rank() OVER (PARTITION BY p_size,material,r_name ORDER BY " ++ supplierOrder ++
  ") <= 100) SELECT p_size,material,r_name," ++ supplierFields ++
  " FROM best JOIN dims USING (sid) ORDER BY p_size,material,r_name"

private def supplierRead (q : Query) : Option String := do
  guard (q.types == ["DECIMAL(15,2)","VARCHAR","VARCHAR","BIGINT","VARCHAR","VARCHAR","VARCHAR","VARCHAR"])
  let pre := "SELECT " ++ supplierFields ++ " FROM part , supplier , partsupp , nation , region WHERE " ++
    "((p_partkey = ps_partkey) AND (s_suppkey = ps_suppkey) AND (p_size = "
  let join := " AND (s_nationkey = n_nationkey) AND (n_regionkey = r_regionkey) AND (r_name = '"
  guard (q.canonical.startsWith pre)
  let (size,a) := cut (q.canonical.drop pre.length) ") AND (p_type ~~ '%"
  let (token,b) := cut a ("')" ++ join)
  let (region,c) := cut b "') AND (ps_supplycost = (SELECT min(ps_supplycost) FROM partsupp , supplier , nation , region WHERE ((p_partkey = ps_partkey) AND (s_suppkey = ps_suppkey)"
  guard (size.toNat?.isSome && tokens.contains token && quoted region)
  let post := join ++ region ++ "'))))) ORDER BY " ++ supplierOrder ++ " LIMIT "
  guard (c.startsWith post)
  let k ← limited (c.drop post.length) 100
  return "SELECT " ++ supplierFields ++ " FROM @state WHERE p_size=" ++ size ++
    s!" AND material='{token}' AND r_name='{region}' ORDER BY " ++ supplierOrder ++ s!" LIMIT {k}"

private def orderFields := "c_name, c_custkey, o_orderkey, o_orderdate, o_totalprice"
private def orderByPrice := "o_totalprice DESC, o_orderdate"

-- Eligibility is computed on lineitems alone. Join and group before
-- ranking, so missing dimensions, duplicate orders and duplicate customers
-- affect the output cardinality and SUM exactly as in the input query.
private def quantityBuild :=
  "WITH totals AS (SELECT l_orderkey,sum(l_quantity) AS qty FROM @unit GROUP BY l_orderkey), " ++
  "complete AS (SELECT " ++ orderFields ++ ", qty, sum(qty) AS total_qty FROM totals " ++
  "JOIN orders ON o_orderkey=l_orderkey JOIN customer ON c_custkey=o_custkey " ++
  "WHERE qty IS NOT NULL GROUP BY " ++ orderFields ++ ", qty) SELECT * FROM complete " ++
  "QUALIFY rank() OVER (PARTITION BY qty ORDER BY " ++ orderByPrice ++ ") <= 150 ORDER BY qty"

private def quantityRead (q : Query) : Option String := do
  guard (q.types == ["VARCHAR","BIGINT","BIGINT","DATE","DECIMAL(15,2)","DECIMAL(38,2)"])
  let pre := "SELECT " ++ orderFields ++ ", sum(l_quantity) FROM customer , orders , lineitem " ++
    "WHERE ((o_orderkey = ANY(SELECT l_orderkey FROM lineitem GROUP BY l_orderkey " ++
    "HAVING (sum(l_quantity) > "
  let post := "))) AND (c_custkey = o_custkey) AND (o_orderkey = l_orderkey)) GROUP BY " ++
    orderFields ++ " ORDER BY " ++ orderByPrice ++ " LIMIT "
  guard (q.canonical.startsWith pre)
  let (bound,lim) := cut (q.canonical.drop pre.length) post
  let cutoff ← bound.toNat?
  let k ← limited lim 150
  return "SELECT " ++ orderFields ++ ", total_qty AS \"sum(l_quantity)\" FROM @state " ++
    s!"WHERE qty>{cutoff} ORDER BY " ++ orderByPrice ++ s!" LIMIT {k}"

-- Clip only the lookup domain, never the rows contributing revenue. The
-- previous distinct ship day is inclusive and the next day is exclusive.
-- A covered integer interval of at most 2557 days decomposes into maximal
-- aligned blocks of widths 1,2,...,2048. At each width only a leftmost
-- odd or rightmost even block lacks its sibling, so retain just those.
private def revenueBuild :=
  "WITH daily AS (SELECT c_mktsegment,l_orderkey,o_orderdate,o_shippriority,l_shipdate," ++
  "sum(l_extendedprice*(1-l_discount)) AS amount FROM customer " ++
  "JOIN orders ON c_custkey=o_custkey JOIN @unit ON o_orderkey=l_orderkey " ++
  "WHERE o_orderdate<DATE '1999-01-01' AND l_shipdate>DATE '1992-01-01' " ++
  "AND l_shipdate>o_orderdate GROUP BY ALL), " ++
  "steps AS (SELECT *, coalesce(lag(l_shipdate) OVER w,greatest(o_orderdate,DATE '1991-12-31')+1) AS lo, " ++
  "sum(amount) OVER (w ROWS BETWEEN CURRENT ROW AND UNBOUNDED FOLLOWING) AS revenue " ++
  "FROM daily WINDOW w AS (PARTITION BY c_mktsegment,l_orderkey,o_orderdate,o_shippriority ORDER BY l_shipdate)), " ++
  "spans AS (SELECT *,lo-DATE '1992-01-01' AS a, least(l_shipdate,DATE '1999-01-01')-DATE '1992-01-01' AS b " ++
  "FROM steps WHERE lo<DATE '1999-01-01'), " ++
  "bounds AS (SELECT *, (a+width-1)//width AS first_block, b//width-1 AS last_block " ++
  "FROM spans JOIN (SELECT 1<<i::INT AS width FROM range(12) t(i)) ON width<=b-a), " ++
  "blocks AS (SELECT *, unnest([IF(first_block%2=1,first_block,NULL), " ++
  "IF(last_block%2=0,last_block,NULL)]) AS bucket FROM bounds WHERE first_block<=last_block) " ++
  "SELECT c_mktsegment,width,bucket,l_orderkey,revenue,o_orderdate,o_shippriority " ++
  "FROM blocks WHERE bucket IS NOT NULL QUALIFY rank() OVER " ++
  "(PARTITION BY c_mktsegment,width,bucket ORDER BY revenue DESC,o_orderdate)<=10 " ++
  "ORDER BY c_mktsegment,width,bucket"

private def supportedDay (s : String) : Bool := Id.run do
  let [y,m,d] := s.splitOn "-" | return false
  let some year := y.toNat? | return false
  let some month := m.toNat? | return false
  let some day := d.toNat? | return false
  let lengths := [31,if year % 4 == 0 then 29 else 28,31,30,31,30,31,31,30,31,30,31]
  return y.length == 4 && m.length == 2 && d.length == 2 && 1992 ≤ year && year ≤ 1998 &&
    0 < month && 0 < day && day ≤ lengths[month-1]?.getD 0

private def revenueRead (q : Query) : Option String := do
  guard (q.types == ["BIGINT","DECIMAL(38,4)","DATE","INTEGER"])
  let pre := "SELECT l_orderkey, sum((l_extendedprice * (1 - l_discount))) AS revenue, o_orderdate, " ++
    "o_shippriority FROM customer , orders , lineitem WHERE ((c_mktsegment = '"
  guard (q.canonical.startsWith pre)
  let (segment,a) := cut (q.canonical.drop pre.length)
    "') AND (c_custkey = o_custkey) AND (l_orderkey = o_orderkey) AND (o_orderdate < CAST('"
  let (day,b) := cut a "' AS date)) AND (l_shipdate > CAST('"
  let post := day ++ "' AS date))) GROUP BY l_orderkey, o_orderdate, o_shippriority ORDER BY revenue DESC, o_orderdate LIMIT "
  guard (quoted segment && supportedDay day && b.startsWith post)
  let k ← limited (b.drop post.length) 10
  return "SELECT l_orderkey,revenue,o_orderdate,o_shippriority FROM @state " ++
    s!"WHERE c_mktsegment='{segment}' AND (DATE '{day}'-DATE '1992-01-01')//width=bucket " ++
    s!"ORDER BY revenue DESC,o_orderdate LIMIT {k}"

private def offer (qs : List Query) (fact : String) (deps keys : List String)
    (build : String) (read : Query → Option String) : List Candidate :=
  let readers := qs.zipIdx.filterMap fun (q,i) => (read q).map fun r => (i,r)
  if readers.isEmpty then [] else [{fact,deps,keys,build,readers,whole := true}]

def plans (qs : List Query) : List Candidate :=
  offer qs "partsupp" ["supplier","nation","region","part"] ["p_size","material","r_name"] supplierBuild supplierRead ++
  offer qs "lineitem" ["orders","customer"] ["c_mktsegment","width","bucket"] revenueBuild revenueRead ++
  offer qs "lineitem" ["orders","customer"] ["qty"] quantityBuild quantityRead

-- Sizing heuristics for compressed catalogue ranks, not hard caps. Extra
-- ties and additional distinct quantities can expand any partition. The
-- publication gate still accounts for actual serialized bytes.
def estimate (c : Candidate) (rows : String → Nat) : Option (Nat × Nat × Nat) := do
  if c.build == supplierBuild then
    let n := min (rows "partsupp") (50*5*5*100)
    return (n,24,n)
  if c.build == revenueBuild then
    let n := 5*2*2557*10
    return (n,12,n)
  guard (c.build == quantityBuild)
  let n := min (rows "orders") (350*150)
  return (n,20,n)

end PartitionRanks

def partitionRanks := PartitionRanks.plans
def partitionRankCost := PartitionRanks.estimate

end SummonDB.Portfolio.Fold
