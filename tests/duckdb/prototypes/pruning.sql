-- Run from the SF2 root containing iceberg/, sorted/ and yearly/.
-- Bound overlap is necessary for a match. It does not count actual I/O.
WITH windows(query, start_date, end_date) AS (VALUES
    ('Q6 / Q20', DATE '1994-01-01', DATE '1995-01-01'),
    ('Q7', DATE '1995-01-01', DATE '1997-01-01'),
    ('Q14', DATE '1995-09-01', DATE '1995-10-01'),
    ('Q15', DATE '1996-01-01', DATE '1996-04-01')
), groups_by_file AS (
    SELECT split_part(file_name, '/', 1) AS layout,
           try_cast(stats_min_value AS DATE) AS lo,
           try_cast(stats_max_value AS DATE) AS hi,
           row_group_num_rows AS n
    FROM parquet_metadata(['iceberg/lineitem/data/*.parquet',
                           'sorted/lineitem/data/*.parquet',
                           'yearly/lineitem/data/*.parquet'])
    WHERE path_in_schema = 'l_shipdate'
)
SELECT query, layout, count(*) AS total_groups,
       count(*) FILTER (WHERE (lo >= end_date OR hi < start_date) IS NOT TRUE) AS candidate_groups,
       sum(n) FILTER (WHERE (lo >= end_date OR hi < start_date) IS NOT TRUE) AS candidate_rows
FROM groups_by_file CROSS JOIN windows GROUP BY query, layout ORDER BY query, layout;
