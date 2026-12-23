-- Requires unique orders and customer keys with complete customer membership.
WITH totals AS (
  SELECT l_orderkey,sum(l_quantity) AS qty FROM lineitem GROUP BY l_orderkey
), best AS (
  SELECT qty,o_custkey,o_orderkey,o_orderdate,o_totalprice
  FROM totals JOIN orders ON o_orderkey=l_orderkey
  QUALIFY rank() OVER (PARTITION BY qty ORDER BY o_totalprice DESC,o_orderdate)<=150
)
SELECT c_name,c_custkey,o_orderkey,o_orderdate,o_totalprice,qty
FROM best JOIN customer ON c_custkey=o_custkey ORDER BY qty;
-- reader
SELECT c_name,c_custkey,o_orderkey,o_orderdate,o_totalprice,qty AS "sum(l_quantity)"
FROM mv WHERE qty>$bound ORDER BY o_totalprice DESC,o_orderdate LIMIT $k;
