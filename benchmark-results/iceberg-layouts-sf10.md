# Automatic Iceberg scan selection · TPC-H SF10

Lean chose at least one alternative for 13 of 22 queries. All results matched DuckDB on the same selected copies. These are separate measurements from the [earlier scheduled layout run](tpch-sf10.md). Four threads, one warmup and two measured physical executions per query. Times in milliseconds exclude planning, copy creation and catalog construction. Both runs used the same SF10 source. Two measurements cannot resolve small differences reliably.

The catalog holds 8 originals and 19 reordered copies. The selector estimates compressed bytes of retained columns in row groups that might satisfy the filters. It keeps the original if projected savings are under 20%, no groups can be ruled out, or changing input order could affect observable results. It does not cost join locality or guarantee the lowest end-to-end time.

Q3 and Q10 retain the original because the Top-N keys do not prove a unique boundary. Q4 and Q5 select an orders copy clustered by status then date, while the previous schedule also clustered lineitem by year and order key. Those four queries account for most of the increase. The selected copies do not certify global output order. All required final sorts and Top-N operations remain in place.

Only changed scans are listed. All other scans read the original.

| Query | Selected copies | DuckDB | SummonDB | Earlier SummonDB | Change (ms) |
|---|---|---:|---:|---:|---:|
| Q1 | `lineitem=sorted` | 303.8640 | 263.2400 | 260.3615 | +2.88 |
| Q2 | `original` | 39.4750 | 34.5925 | 34.5315 | +0.06 |
| Q3 | `original` | 241.2910 | 243.1330 | 134.3305 | +108.80 |
| Q4 | `orders=o_orderstatus` | 114.5275 | 111.7940 | 94.9575 | +16.84 |
| Q5 | `orders=o_orderstatus` | 218.7070 | 220.2195 | 152.0660 | +68.15 |
| Q6 | `lineitem=sorted` | 24.7630 | 25.2660 | 25.5860 | -0.32 |
| Q7 | `lineitem=yearly` | 141.1425 | 140.5210 | 141.0300 | -0.51 |
| Q8 | `orders=yearly` | 294.7905 | 296.9670 | 304.8320 | -7.87 |
| Q9 | `original` | 678.7955 | 620.8460 | 621.4130 | -0.57 |
| Q10 | `original` | 338.4310 | 318.2990 | 201.8510 | +116.45 |
| Q11 | `original` | 36.8350 | 24.6775 | 24.7970 | -0.12 |
| Q12 | `lineitem=l_receiptdate` | 72.7605 | 72.9200 | 76.6580 | -3.74 |
| Q13 | `original` | 683.9025 | 466.5080 | 467.1755 | -0.67 |
| Q14 | `lineitem=sorted` | 51.4880 | 33.0465 | 32.6960 | +0.35 |
| Q15 | `lineitem=sorted` | 30.4655 | 30.5270 | 30.6485 | -0.12 |
| Q16 | `original` | 79.9350 | 82.9505 | 82.6985 | +0.25 |
| Q17 | `part=p_brand` | 304.8000 | 304.1655 | 304.7525 | -0.59 |
| Q18 | `original` | 477.3775 | 244.4860 | 246.0180 | -1.53 |
| Q19 | `part=p_size` | 229.5585 | 222.4515 | 221.7970 | +0.65 |
| Q20 | `lineitem=sorted` | 98.3430 | 91.7925 | 91.6005 | +0.19 |
| Q21 | `orders=o_orderstatus` | 565.8455 | 414.7265 | 420.7435 | -6.02 |
| Q22 | `original` | 97.9205 | 91.3830 | 91.5735 | -0.19 |
| Total | | 5125.0185 | 4354.5125 | 4062.1175 | +292.40 |

## Catalog

| Table | Layout | Rows | Row groups | Compressed column data (MiB) |
|---|---|---:|---:|---:|
| nation | iceberg | 25 | 1 | 0.0 |
| region | iceberg | 5 | 1 | 0.0 |
| part | iceberg | 2,000,000 | 3 | 59.6 |
| part | p_brand | 2,000,000 | 3 | 56.9 |
| part | p_size | 2,000,000 | 3 | 58.3 |
| supplier | iceberg | 100,000 | 1 | 7.5 |
| supplier | s_nationkey | 100,000 | 1 | 7.4 |
| supplier | s_acctbal | 100,000 | 1 | 7.6 |
| partsupp | iceberg | 8,000,000 | 12 | 391.4 |
| partsupp | ps_suppkey | 8,000,000 | 11 | 388.3 |
| partsupp | ps_partkey | 8,000,000 | 11 | 390.6 |
| customer | iceberg | 1,500,000 | 3 | 117.4 |
| customer | c_nationkey | 1,500,000 | 3 | 115.7 |
| customer | c_mktsegment | 1,500,000 | 3 | 117.0 |
| orders | iceberg | 15,000,000 | 20 | 545.6 |
| orders | sorted | 15,000,000 | 19 | 540.0 |
| orders | yearly | 15,000,000 | 19 | 539.1 |
| orders | o_custkey | 15,000,000 | 19 | 507.3 |
| orders | o_orderstatus | 15,000,000 | 19 | 538.0 |
| lineitem | iceberg | 59,986,052 | 83 | 1,986.3 |
| lineitem | sorted | 59,986,052 | 86 | 2,025.1 |
| lineitem | yearly | 59,986,052 | 86 | 1,930.7 |
| lineitem | l_receiptdate | 59,986,052 | 86 | 2,011.5 |
| lineitem | l_partkey | 59,986,052 | 86 | 1,885.7 |
| lineitem | l_suppkey | 59,986,052 | 86 | 1,931.1 |
| lineitem | l_orderkey | 59,986,052 | 86 | 1,988.0 |
| lineitem | l_shipmode | 59,986,052 | 86 | 2,040.1 |
