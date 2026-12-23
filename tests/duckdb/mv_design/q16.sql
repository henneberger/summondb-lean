SELECT p_brand, p_type, p_size, count(DISTINCT ps_suppkey) AS supplier_cnt
FROM partsupp JOIN part ON p_partkey = ps_partkey
WHERE ps_suppkey NOT IN (
  SELECT s_suppkey FROM supplier WHERE s_comment LIKE '%Customer%Complaints%'
)
GROUP BY p_brand, p_type, p_size
ORDER BY p_size, p_brand, p_type;
-- reader
SELECT p_brand, p_type, p_size, supplier_cnt FROM mv
WHERE p_brand <> $brand AND p_type NOT LIKE $prefix AND p_size IN $sizes
ORDER BY supplier_cnt DESC, p_brand, p_type, p_size;
