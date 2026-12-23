-- DuckDB 2.0.1, set variable md to a pinned Iceberg lineitem metadata JSON.
-- filename identifies a file within this read-only experiment only.
LOAD iceberg;
SET threads=4;
CREATE TEMP VIEW li AS SELECT * FROM iceberg_scan(getvariable('md'), filename=true);
CREATE TEMP TABLE daily AS
SELECT filename, l_shipdate, l_returnflag, l_linestatus,
       count(*) AS n, sum(l_quantity) AS qty, sum(l_extendedprice) AS base,
       sum(l_extendedprice*(1-l_discount)) AS net,
       sum(l_extendedprice*(1-l_discount)*(1+l_tax)) AS charge,
       sum(l_discount) AS disc
FROM li GROUP BY ALL;

-- Compare exact average numerators and verify that one denominator suffices.
CREATE TEMP VIEW rolled AS
SELECT l_returnflag,l_linestatus,sum(n),sum(qty),sum(base),sum(net),sum(charge),sum(disc)
FROM daily WHERE l_shipdate <= DATE '1998-09-02' GROUP BY ALL;
CREATE TEMP VIEW direct AS
SELECT l_returnflag,l_linestatus,count(*),sum(l_quantity),sum(l_extendedprice),
       sum(l_extendedprice*(1-l_discount)),sum(l_extendedprice*(1-l_discount)*(1+l_tax)),
       sum(l_discount)
FROM li WHERE l_shipdate <= DATE '1998-09-02' GROUP BY ALL;
SELECT CASE WHEN EXISTS (SELECT 1 FROM li WHERE l_quantity IS NULL OR
    l_extendedprice IS NULL OR l_discount IS NULL OR l_tax IS NULL)
    OR EXISTS (FROM rolled EXCEPT ALL FROM direct)
    OR EXISTS (FROM direct EXCEPT ALL FROM rolled)
    THEN error('Q1 state mismatch or nullable inputs') ELSE 'ok' END AS q1;

CREATE TEMP TABLE filtered AS
SELECT filename,l_shipdate,sum(l_extendedprice*l_discount) AS revenue
FROM li WHERE l_discount BETWEEN 0.05 AND 0.07 AND l_quantity < 24 GROUP BY ALL;
SELECT CASE WHEN (SELECT sum(revenue) FROM filtered WHERE year(l_shipdate)=1994)
    IS DISTINCT FROM (SELECT sum(l_extendedprice*l_discount) FROM li
    WHERE l_discount BETWEEN 0.05 AND 0.07 AND l_quantity < 24
    AND l_shipdate >= DATE '1994-01-01' AND l_shipdate < DATE '1995-01-01')
    THEN error('Q6 mismatch') ELSE 'ok' END AS q6;

SELECT sum(n) AS rows_seen,count(DISTINCT filename) AS files,count(*) AS q1_daily,
       count(DISTINCT (filename,l_returnflag,l_linestatus))
         FILTER (WHERE l_shipdate <= DATE '1998-09-02') AS q1_fixed,
       (SELECT count(*) FROM filtered) AS q6_daily,
       (SELECT count(*) FROM (SELECT filename,l_suppkey FROM li
        WHERE l_shipdate >= DATE '1996-01-01' AND l_shipdate < DATE '1996-04-01'
        GROUP BY ALL)) AS q15_quarter,
       (SELECT count(*) FROM (SELECT filename,l_orderkey FROM li GROUP BY ALL)) AS q18_orders
FROM daily;
