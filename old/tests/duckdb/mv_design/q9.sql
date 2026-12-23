-- Only single nonempty tokens from the snapshot dictionary are covered.
WITH words AS MATERIALIZED (
  SELECT DISTINCT p_partkey, unnest(string_split(p_name,' ')) AS word FROM part
), vocabulary AS (SELECT DISTINCT word FROM words WHERE word<>''),
matches AS (
  SELECT DISTINCT w.p_partkey, v.word AS needle
  FROM words w JOIN (
    SELECT a.word AS token,b.word FROM vocabulary a JOIN vocabulary b ON contains(a.word,b.word)
  ) v ON w.word=v.token
)
SELECT needle,n_name AS nation,extract(year FROM o_orderdate) AS o_year,
       sum(l_extendedprice*(1-l_discount)-ps_supplycost*l_quantity) AS sum_profit
FROM lineitem JOIN matches ON p_partkey=l_partkey
JOIN partsupp ON ps_partkey=l_partkey AND ps_suppkey=l_suppkey
JOIN supplier ON s_suppkey=l_suppkey JOIN nation ON s_nationkey=n_nationkey
JOIN orders ON o_orderkey=l_orderkey
GROUP BY 1,2,3 ORDER BY 1,2,3 DESC;
-- reader
SELECT nation,o_year,sum_profit FROM mv WHERE needle=$needle ORDER BY nation,o_year DESC;
