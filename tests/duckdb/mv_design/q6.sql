SELECT l_shipdate, l_discount, l_quantity, sum(l_extendedprice*l_discount) AS revenue
FROM lineitem GROUP BY ALL ORDER BY l_shipdate, l_discount, l_quantity;
-- reader
SELECT sum(revenue) AS revenue FROM mv
WHERE l_shipdate >= $lo::DATE AND l_shipdate < $hi::DATE
  AND l_discount BETWEEN $a::DECIMAL(3,2) AND $b::DECIMAL(3,2)
  AND l_quantity < $qty;
