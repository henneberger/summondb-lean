# TPC-H on Iceberg v3 with smaller Parquet row groups

The most repeatable SF10 improvement was Q14. With 131,072 rows per group,
the September 1995 filter retained 786,432 candidate rows across six groups.
The original ship-date layout retained 1,400,832 across two. Execution took
about 13% less time in both passes. Q15 retained fewer rows too, with no
timing improvement at SF10. Keep the smaller copy optional.

## SF10 automatic selection

The control catalog contained the eight originals and the date and yearly
copies of orders and lineitem. The treatment added a Snappy rewrite of the
same date-sorted lineitem files, preserving field IDs and order within each
file. That adds about 2.1 GiB and takes the group count from 86 to 459 for
the rewritten copy. The existing Lean selector compares projected compressed
bytes after checking filter overlap. DuckDB executes the selected Iceberg
scan. No query-specific rules were added.

Each cell shows the first and reverse pass medians in milliseconds for
SummonDB. Each pass used four threads, one warmup and seven measured physical
executions per query. Copy creation, catalog building and planning are excluded.
Both engines used the same selected layouts and their results matched.
A separate correctness run with the expanded catalog passed all 22 queries.
Q12 was identified in that run and timed separately in both orders.
Candidate rows come from ship-date bounds alone and do not measure actual I/O.

| Query | Control (sorted) | With extra copy | Selected lineitem | Candidate rows before → after |
|---|---:|---:|---|---:|
| Q14 | 32.27 / 32.92 | 28.03 / 28.83 | rg131072 | 1,400,832 → 786,432 |
| Q12 | 75.18 / 74.86 | 69.48 / 69.34 | rg131072 | — |
| Q15 | 30.36 / 31.33 | 31.02 / 31.53 | rg131072 | 3,502,080 → 2,359,296 |
| Q6 | 25.26 / 26.31 | 23.67 / 29.90 | rg131072 | 9,805,824 → 9,306,112 |
| Q20 | 91.54 / 92.36 | 91.09 / 92.48 | sorted | 9,805,824 → 9,805,824 |
| Q1 | 266.00 / 278.48 | 265.31 / 247.63 | rg131072 | — |

Q6 changed direction across passes. Q1 also varied substantially. These
measurements do not establish a workload-wide speedup.

## SF2 fixed layout comparison

All three copies were republished from the same ship-date-sorted source with
Snappy. Each ran as the lineitem table alongside the original dimensions and
orders, with fresh catalog evidence. Same protocol with nine measured runs
per pass and no automatic layout choice. All results matched DuckDB.

| Query | 700,416 rows | 131,072 rows | 65,536 rows |
|---|---:|---:|---:|
| Q14 | 15.26 / 15.15 | 10.30 / 10.31 | 11.53 / 10.57 |
| Q15 | 12.19 / 12.07 | 5.45 / 5.48 | 7.85 / 7.82 |
| Q6 | 7.19 / 7.22 | 6.97 / 7.00 | 8.11 / 8.21 |
| Q20 | 30.60 / 30.11 | 28.71 / 28.80 | 30.92 / 30.94 |
| Q1 | 61.55 / 57.19 | 50.96 / 54.02 | 52.04 / 51.84 |

Q15 retained 524,288 candidate rows at both smaller sizes, split across
four or eight groups. Minimizing candidate rows alone misses the cost of
processing more groups.

## Adding a copy to the benchmark catalog

Use a trusted, stamped fixture from the [layout instructions](../tests/duckdb/prototypes/README.md).
Set ICEBERG_CLASSPATH for the Java publisher (tested with Java 21, Apache
Iceberg 1.11.0, Parquet and Hadoop dependencies). Use a fresh output path.
The catalog builder checks both snapshot links from the original through
the sorted copy to the rewrite. Repeat the layout flag to include more sizes.

```sh
P=tests/duckdb/prototypes
python3 -B "$P/uncompressed.py" "$DUCKDB_DIR/duckdb" \
  "$ROOT/sorted/lineitem" "$ROOT/rg131072/lineitem" --codec snappy --group-rows 131072
python3 -B "$P/layout_catalog.py" "$DUCKDB_DIR/duckdb" "$ROOT" \
  --catalog-only --row-group-layout rg131072
"$P/measure.sh" "$BENCH" "$ROOT" 10
```

Rebuilding the catalog without the flag excludes this copy. Other stamped
layouts in ROOT are eligible as usual. To isolate this comparison, use a
fixture root with only iceberg, sorted and yearly before adding the rewrite.
