import SummonDB.Portfolio.PartitionRanks

/-! Dispatch tests for the DuckDB 2.0.1 canonical serializer. Every
eligible reader must cover the full parameter domain of its producer. -/
namespace SummonDB.Tests.PartitionRanks
open SummonDB.Portfolio.Fold

private def q2 : Query := {
  ast := .null
  types := ["DECIMAL(15,2)", "VARCHAR", "VARCHAR", "BIGINT", "VARCHAR", "VARCHAR", "VARCHAR", "VARCHAR"]
  canonical :=
    "SELECT s_acctbal, s_name, n_name, p_partkey, p_mfgr, s_address, s_phone, s_comment FROM part " ++
    ", supplier , partsupp , nation , region WHERE ((p_partkey = ps_partkey) AND (s_suppkey = " ++
    "ps_suppkey) AND (p_size = 15) AND (p_type ~~ '%BRASS') AND (s_nationkey = n_nationkey) AND " ++
    "(n_regionkey = r_regionkey) AND (r_name = 'EUROPE') AND (ps_supplycost = (SELECT " ++
    "min(ps_supplycost) FROM partsupp , supplier , nation , region WHERE ((p_partkey = ps_partkey) " ++
    "AND (s_suppkey = ps_suppkey) AND (s_nationkey = n_nationkey) AND (n_regionkey = r_regionkey) " ++
    "AND (r_name = 'EUROPE'))))) ORDER BY s_acctbal DESC, n_name, s_name, p_partkey LIMIT 100" }

private def q3 : Query := {
  ast := .null
  types := ["BIGINT", "DECIMAL(38,4)", "DATE", "INTEGER"]
  canonical :=
    "SELECT l_orderkey, sum((l_extendedprice * (1 - l_discount))) AS revenue, o_orderdate, " ++
    "o_shippriority FROM customer , orders , lineitem WHERE ((c_mktsegment = 'BUILDING') AND " ++
    "(c_custkey = o_custkey) AND (l_orderkey = o_orderkey) AND (o_orderdate < CAST('1995-03-15' AS " ++
    "date)) AND (l_shipdate > CAST('1995-03-15' AS date))) GROUP BY l_orderkey, o_orderdate, " ++
    "o_shippriority ORDER BY revenue DESC, o_orderdate LIMIT 10" }

private def q18 : Query := {
  ast := .null
  types := ["VARCHAR", "BIGINT", "BIGINT", "DATE", "DECIMAL(15,2)", "DECIMAL(38,2)"]
  canonical :=
    "SELECT c_name, c_custkey, o_orderkey, o_orderdate, o_totalprice, sum(l_quantity) FROM " ++
    "customer , orders , lineitem WHERE ((o_orderkey = ANY(SELECT l_orderkey FROM lineitem GROUP " ++
    "BY l_orderkey HAVING (sum(l_quantity) > 300))) AND (c_custkey = o_custkey) AND (o_orderkey = " ++
    "l_orderkey)) GROUP BY c_name, c_custkey, o_orderkey, o_orderdate, o_totalprice ORDER BY " ++
    "o_totalprice DESC, o_orderdate LIMIT 100" }


private def bind (q : Query) (a b : String) : Query :=
  {q with canonical := q.canonical.replace a b}

private def rejects (q : Query) := (partitionRanks [q]).isEmpty

#guard rejects (bind q2 "%BRASS" "%RASS")
#guard rejects (bind q2 "%BRASS" "_BRASS")
#guard rejects (bind q2 "'EUROPE')))))" "'AFRICA')))))")
#guard rejects (bind q2 "LIMIT 100" "LIMIT 101")
#guard rejects (bind q2 "s_acctbal DESC" "s_acctbal ASC")
#guard rejects (bind q3 "1995-03-15" "1999-01-01")
#guard rejects (bind q3 "1995-03-15" "1995-02-29")
#guard rejects (bind q3 "o_orderdate < CAST('1995-03-15" "o_orderdate < CAST('1995-03-14")
#guard rejects (bind q3 "LIMIT 10" "LIMIT 11")
#guard rejects (bind q18 "LIMIT 100" "LIMIT 151")
#guard rejects (bind q18 "> 300" ">= 300")
#guard rejects (bind q18 "DESC" "ASC")
#guard rejects {q18 with types := ["BIGINT"]}

-- Multiple bindings share a build. Readers retain their own input positions
-- even if the catalogue starts with an ineligible shape.
private def plans := partitionRanks [
  bind q18 "LIMIT 100" "LIMIT 151",
  q2, q3, q18,
  bind (bind q2 "EUROPE" "MIDDLE EAST") "%BRASS" "%TIN",
  bind q3 "1995-03-15" "1992-02-29",
  bind (bind q18 "> 300" "> 220") "LIMIT 100" "LIMIT 150"]

#guard plans.map (fun p => p.readers.map Prod.fst) == [[1,4],[2,5],[3,6]]
#guard plans.all fun p => p.whole && (partitionRankCost p (fun _ => 1000)).isSome
#guard plans.map Candidate.build == (partitionRanks [q18,q3,q2]).map Candidate.build

end SummonDB.Tests.PartitionRanks
