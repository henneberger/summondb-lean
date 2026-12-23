import SummonDB.Portfolio.Rollup

/-! Split the common four-table revenue join from independent geographic
aggregations. Preserve bag multiplicities by joining each additional dimension
only inside its own branch. Reuse the checked rolling readers and their exact
date and parameter domains. The orders file is the output ownership key. -/
namespace SummonDB.Portfolio.Fold.Geography

private def common :=
  "SELECT o_orderdate,l_shipdate,l_partkey,c_nationkey,s_nationkey," ++
  "l_extendedprice*(1-l_discount) AS revenue FROM @lines " ++
  "JOIN @unit ON l_orderkey=o_orderkey JOIN customer ON c_custkey=o_custkey " ++
  "JOIN supplier ON s_suppkey=l_suppkey"

private structure Branch where
  name : String
  expected : String
  query : String

-- Require the complete canonical lifted producer. A remaining predicate
-- (including a pinned date literal) prevents substitution of that branch.
private def sameNation : Branch :=
  ⟨"domestic","SELECT filename, o_orderdate, r_name, n_name, sum((l_extendedprice * (1 - l_discount))) AS m0 " ++
    "FROM customer , orders , @unit , supplier , nation , region WHERE (c_custkey = o_custkey) AND " ++
    "(l_orderkey = o_orderkey) AND (l_suppkey = s_suppkey) AND (c_nationkey = s_nationkey) AND " ++
    "(s_nationkey = n_nationkey) AND (n_regionkey = r_regionkey) GROUP BY filename, o_orderdate, r_name, n_name",
    "SELECT o_orderdate,r_name,n_name,sum(revenue) AS m0 FROM sales " ++
    "JOIN nation ON s_nationkey=n_nationkey JOIN region ON n_regionkey=r_regionkey " ++
    "WHERE c_nationkey=s_nationkey GROUP BY 1,2,3"⟩

private def directions : Branch :=
  ⟨"direction","SELECT filename, supp_nation, cust_nation, l_year, sum(volume) AS m0 FROM " ++
    "(SELECT filename, n1.n_name AS supp_nation, n2.n_name AS cust_nation, date_part('YEAR', l_shipdate) AS l_year, " ++
    "(l_extendedprice * (1 - l_discount)) AS volume FROM supplier , @unit , orders , customer , nation AS n1 , nation AS n2 " ++
    "WHERE ((s_suppkey = l_suppkey) AND (o_orderkey = l_orderkey) AND (c_custkey = o_custkey) AND " ++
    "(s_nationkey = n1.n_nationkey) AND (c_nationkey = n2.n_nationkey))) AS shipping GROUP BY filename, supp_nation, cust_nation, l_year",
    "SELECT a.n_name AS supp_nation,b.n_name AS cust_nation,year(l_shipdate) AS l_year,sum(revenue) AS m0 " ++
    "FROM sales JOIN nation a ON s_nationkey=a.n_nationkey JOIN nation b ON c_nationkey=b.n_nationkey GROUP BY 1,2,3"⟩

private def market : Branch :=
  ⟨"market","SELECT filename, o_year, r_name, p_type, nation, sum(volume) AS volume FROM " ++
    "(SELECT filename, r_name, p_type, date_part('YEAR', o_orderdate) AS o_year, (l_extendedprice * (1 - l_discount)) AS volume, " ++
    "n2.n_name AS nation FROM part , supplier , @unit , orders , customer , nation AS n1 , nation AS n2 , region " ++
    "WHERE (p_partkey = l_partkey) AND (s_suppkey = l_suppkey) AND (l_orderkey = o_orderkey) AND (o_custkey = c_custkey) AND " ++
    "(c_nationkey = n1.n_nationkey) AND (n1.n_regionkey = r_regionkey) AND (s_nationkey = n2.n_nationkey)) AS all_nations " ++
    "GROUP BY filename, o_year, r_name, p_type, nation",
    "SELECT year(o_orderdate) AS o_year,r_name,p_type,b.n_name AS nation,sum(revenue) AS volume " ++
    "FROM sales JOIN part ON l_partkey=p_partkey JOIN nation a ON c_nationkey=a.n_nationkey " ++
    "JOIN region ON a.n_regionkey=r_regionkey JOIN nation b ON s_nationkey=b.n_nationkey GROUP BY 1,2,3,4"⟩

def candidates (qs : List Query) (joint : Bool) : List Candidate := Id.run do
  let roots := rollups qs true ++ markets qs true
  let mut out := []
  for branches in [[sameNation],[directions],[market],[sameNation,directions],[sameNation,market],
                   [directions,market],[sameNation,directions,market]] do
    if !joint && branches.length > 1 then continue
    if !branches.all (fun b => roots.any (·.build == b.expected)) then continue
    let programs := branches.map fun b => s!"SELECT '{b.name}' AS grain,* FROM ({b.query})"
    let readers := branches.flatMap fun b =>
      (roots.filter (·.build == b.expected)).flatMap fun c => c.readers.map fun (i,r) =>
        (i,r.replace "@state" s!"(FROM @state WHERE grain='{b.name}')")
    let names := branches.map Branch.name
    let deps := ["lineitem","supplier","customer","nation"] ++
      (if names == ["direction"] then [] else ["region"]) ++
      (if names.contains "market" then ["part"] else [])
    let mat := if branches.length > 1 then "MATERIALIZED " else ""
    let sql := "WITH sales AS " ++ mat ++ "(" ++ common ++ ") " ++
      String.intercalate " UNION ALL BY NAME " programs
    out := {fact := "orders",deps,keys := "order_units" :: names,build := sql,readers} :: out
  return out

end SummonDB.Portfolio.Fold.Geography
