-- Pinned to the same DuckDB 2.0.1 Unicode tables as the function inventory.
WITH chars AS (
  SELECT i, chr(i::INTEGER) AS ch FROM (SELECT * FROM range(1,55296) UNION ALL SELECT * FROM range(57344,1114112)) r(i)
  WHERE i NOT BETWEEN 55296 AND 57343
)
SELECT i, unicode(lower(ch)), unicode(upper(ch)) FROM chars
WHERE ch != lower(ch) OR ch != upper(ch)
ORDER BY i;
