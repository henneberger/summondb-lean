-- One interval per distinct ship day. On [lo,hi) the suffix sum is constant.
WITH daily AS (
  SELECT c_mktsegment,l_orderkey,o_orderdate,o_shippriority,l_shipdate,
         sum(l_extendedprice*(1-l_discount)) AS amount
  FROM customer JOIN orders ON c_custkey=o_custkey JOIN lineitem ON o_orderkey=l_orderkey
  WHERE l_shipdate>o_orderdate+1
  GROUP BY ALL
), steps AS (
  SELECT *, coalesce(lag(l_shipdate) OVER w,o_orderdate+1) AS lo,
         sum(amount) OVER (w ROWS BETWEEN CURRENT ROW AND UNBOUNDED FOLLOWING) AS revenue
  FROM daily WINDOW w AS (
    PARTITION BY c_mktsegment,l_orderkey,o_orderdate,o_shippriority ORDER BY l_shipdate)
), spans AS (
  SELECT *, lo-DATE '1970-01-01' AS a, l_shipdate-DATE '1970-01-01' AS b FROM steps
), bounds AS (
  SELECT *, (a+width-1)//width AS first_block, b//width-1 AS last_block
  FROM spans JOIN (SELECT 1<<i::INT AS width FROM range(8) t(i)) ON width<=b-a
), blocks AS (
  -- Retain maximal aligned blocks. A lone right child on the left edge
  -- or a lone left child on the right edge cannot merge with its sibling.
  SELECT *, unnest([IF(first_block%2=1,first_block,NULL),
                    IF(last_block%2=0,last_block,NULL)]) AS bucket
  FROM bounds WHERE first_block<=last_block
)
SELECT c_mktsegment,width,bucket,l_orderkey,revenue,o_orderdate,o_shippriority
FROM blocks WHERE bucket IS NOT NULL
QUALIFY rank() OVER (PARTITION BY c_mktsegment,width,bucket ORDER BY revenue DESC,o_orderdate)<=10;
-- reader
SELECT l_orderkey,revenue,o_orderdate,o_shippriority FROM mv
WHERE c_mktsegment=$segment AND ($cutoff::DATE-DATE '1970-01-01')//width=bucket
ORDER BY revenue DESC,o_orderdate LIMIT 10;
