import SummonDB.Portfolio.Fold

/-! Push a grouped monetary sum below dimension joins. The remaining
grouping preserves multiplicities even when customer keys are nonunique.
Only accept the canonical catalogue projection and half-open whole months. -/
namespace SummonDB.Portfolio.Fold.CustomerRevenue

private def projection := "SELECT c_custkey, c_name, "
private def fields := " AS revenue, c_acctbal, n_name, c_address, c_phone, c_comment FROM customer , "
private def start := projection ++ "sum((l_extendedprice * (1 - l_discount)))" ++ fields ++
  "orders , lineitem , nation WHERE ((c_custkey = o_custkey) AND (l_orderkey = o_orderkey) AND (o_orderdate >= CAST('"
private def middle := "' AS date)) AND (o_orderdate < CAST('"
private def ending := " AND (c_nationkey = n_nationkey)) GROUP BY c_custkey, c_name, c_acctbal, c_phone, n_name, c_address, c_comment ORDER BY revenue DESC LIMIT 20"

private def aligned (s : String) : Bool :=
  s.length == 10 && s.endsWith "-01" && (s.take 4).toList.all Char.isDigit &&
    (s.drop 4).startsWith "-" && ((s.drop 5).take 2).toList.all Char.isDigit &&
    (List.range 12).any (fun i => ((s.drop 5).take 2).toNat? == some (i+1)) &&
    s.take 4 != "0000"

private def parse (q : Query) (i : Nat) : Option Candidate := do
  guard (q.canonical.startsWith start && q.types[2]? == some "DECIMAL(38,4)")
  let (lo,rest) := cut (q.canonical.drop start.length) middle
  let (hi,tail) := cut rest "' AS date)) AND (l_returnflag = 'R')"
  guard (aligned lo && aligned hi && tail == ending)
  let build := "SELECT filename, date_trunc('month', o_orderdate) AS bucket_month, o_custkey, " ++
    "sum(l_extendedprice * (1 - l_discount)) AS partial_revenue FROM @unit " ++
    "JOIN lineitem ON l_orderkey = o_orderkey WHERE l_returnflag = 'R' " ++
    "GROUP BY 1, 2, 3 ORDER BY 2, 3"
  let reader := projection ++ "sum(partial_revenue)" ++ fields ++
    "@state , nation WHERE ((c_custkey = o_custkey) AND (bucket_month >= DATE '" ++ lo ++
    "') AND (bucket_month < DATE '" ++ hi ++ "')" ++ ending
  return {fact := "orders", deps := ["lineitem"], keys := ["bucket_month","o_custkey"],
          build, readers := [(i,reader)]}

-- A maximum over interval totals cannot be computed from monthly
-- maxima. Sum by supplier over the requested months first, including
-- every supplier tied for the maximum. Use a whole snapshot witness
-- because grouping before storage collapses file boundaries.
private def supplier (q : Query) (i : Nat) : Option Candidate := do
  let pre := "WITH revenue AS (SELECT l_suppkey AS supplier_no, sum((l_extendedprice * (1 - l_discount))) AS total_revenue FROM lineitem WHERE ((l_shipdate >= CAST('"
  let mid := "' AS date)) AND (l_shipdate < CAST('"
  let post := ") SELECT s_suppkey, s_name, s_address, s_phone, total_revenue FROM supplier , revenue WHERE ((s_suppkey = supplier_no) AND (total_revenue = (SELECT max(total_revenue) FROM revenue))) ORDER BY s_suppkey"
  guard (q.canonical.startsWith pre && q.types[4]? == some "DECIMAL(38,4)")
  let (lo,rest) := cut (q.canonical.drop pre.length) mid
  let (hi,tail) := cut rest "' AS date))) GROUP BY supplier_no"
  guard (aligned lo && aligned hi && tail == post)
  let build := "SELECT date_trunc('month', l_shipdate) AS bucket_month, l_suppkey AS supplier_no, " ++
    "sum(l_extendedprice * (1 - l_discount)) AS subtotal FROM @unit GROUP BY 1,2 ORDER BY 1,2"
  let reader := "WITH revenue AS (SELECT supplier_no, sum(subtotal) AS total_revenue FROM @state " ++
    "WHERE bucket_month >= DATE '" ++ lo ++ "' AND bucket_month < DATE '" ++ hi ++
    "' GROUP BY supplier_no" ++ post
  return {fact := "lineitem", deps := [], keys := ["bucket_month","supplier_no"],
          build, whole := true, readers := [(i,reader)]}

def candidates (qs : List Query) : List Candidate :=
  qs.zipIdx.filterMap fun (q,i) => parse q i <|> supplier q i

-- Heuristic for the catalogue's returned orders. Actual compressed size
-- is checked before publication. Charge a customer scan on every read.
def cost (c : Candidate) (rows : String → Nat) : Option (Nat × Nat × Nat) := do
  if c.keys == ["bucket_month","supplier_no"] && c.whole then
    let groups := min (rows "lineitem") (84 * rows "supplier")
    return (groups,12,rows "supplier" + groups / 12)
  guard (c.keys == ["bucket_month","o_custkey"] && c.fact == "orders")
  let groups := rows "orders" / 2
  return (groups,14,groups + rows "customer" + rows "nation")

end SummonDB.Portfolio.Fold.CustomerRevenue
