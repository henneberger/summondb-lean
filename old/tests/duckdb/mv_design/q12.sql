SELECT l_receiptdate, l_shipmode,
  count(*) FILTER (WHERE o_orderpriority IN ('1-URGENT','2-HIGH')) AS high_n,
  count(*) FILTER (WHERE o_orderpriority NOT IN ('1-URGENT','2-HIGH')) AS low_n
FROM lineitem JOIN orders ON l_orderkey=o_orderkey
WHERE l_shipdate < l_commitdate AND l_commitdate < l_receiptdate
GROUP BY l_receiptdate, l_shipmode;
-- reader
SELECT l_shipmode, sum(high_n) AS high_line_count, sum(low_n) AS low_line_count
FROM mv WHERE l_receiptdate >= $lo::DATE AND l_receiptdate < $hi::DATE
  AND l_shipmode IN $modes
GROUP BY l_shipmode ORDER BY l_shipmode;
