WITH winners AS (
  SELECT p_partkey, p_size, regexp_extract(p_type, '[^ ]+$') AS material,
         p_mfgr, r_name, n_name, s_suppkey, s_acctbal, s_name
  FROM part JOIN partsupp ON p_partkey=ps_partkey
  JOIN supplier ON s_suppkey=ps_suppkey
  JOIN nation ON s_nationkey=n_nationkey
  JOIN region ON n_regionkey=r_regionkey
  QUALIFY ps_supplycost=min(ps_supplycost) OVER (PARTITION BY p_partkey,r_name)
)
SELECT * FROM winners
QUALIFY rank() OVER (PARTITION BY p_size,material,r_name
                     ORDER BY s_acctbal DESC,n_name,s_name,p_partkey) <= 100;
-- merge
WITH best AS (
  SELECT * FROM partials
  QUALIFY rank() OVER (PARTITION BY p_size,material,r_name
                       ORDER BY s_acctbal DESC,n_name,s_name,p_partkey) <= 100
)
SELECT b.*, s_address, s_phone, s_comment
FROM best b JOIN supplier USING (s_suppkey)
ORDER BY p_size,material,r_name;
-- reader
SELECT s_acctbal,s_name,n_name,p_partkey,p_mfgr,s_address,s_phone,s_comment
FROM mv WHERE p_size=$size AND material=$material AND r_name=$region
ORDER BY s_acctbal DESC,n_name,s_name,p_partkey LIMIT 100;
