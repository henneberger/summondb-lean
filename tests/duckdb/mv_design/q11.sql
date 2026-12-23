WITH inventory AS (
  SELECT n_name,ps_partkey,sum(ps_supplycost*ps_availqty) AS value
  FROM partsupp JOIN supplier ON ps_suppkey=s_suppkey
  JOIN nation ON s_nationkey=n_nationkey
  GROUP BY n_name,ps_partkey
)
SELECT *, sum(value) OVER (PARTITION BY n_name) AS subtotal,
       row_number() OVER (PARTITION BY n_name ORDER BY value DESC NULLS LAST,ps_partkey) AS pos
FROM inventory QUALIFY pos <= 257;
-- merge
SELECT * FROM partials ORDER BY n_name,pos;
-- guard
-- If false the reader is incomplete. Fall back to the original query.
SELECT max(value) FILTER (WHERE pos=257) IS NULL
    OR sum(subtotal) FILTER (WHERE pos=1) IS NULL
    OR max(value) FILTER (WHERE pos=257) <=
       sum(subtotal) FILTER (WHERE pos=1) * $fraction::DECIMAL(11,10)
FROM mv WHERE n_name=$nation;
-- reader
WITH country AS (FROM mv WHERE n_name=$nation),
cut AS (
  SELECT sum(subtotal) FILTER (WHERE pos=1) * $fraction::DECIMAL(11,10) AS threshold
  FROM country
)
SELECT ps_partkey,value FROM country,cut
WHERE pos<=256 AND value>threshold ORDER BY value DESC;
