# SF1 materializations off and on

All 88 results matched. Total foreground time was 3.906 s off and 2.233 s on (1.75×).

| Query | Off ms | On ms | Speedup | State reads |
|---|---:|---:|---:|---:|
| Q1 | 133.92 | 44.06 | 3.04× | 4/4 |
| Q2 | 54.02 | 57.82 | 0.93× | 4/4 |
| Q3 | 147.20 | 64.47 | 2.28× | 4/4 |
| Q4 | 127.02 | 38.59 | 3.29× | 4/4 |
| Q5 | 141.50 | 44.93 | 3.15× | 4/4 |
| Q6 | 69.98 | 47.43 | 1.48× | 4/4 |
| Q7 | 157.68 | 45.73 | 3.45× | 4/4 |
| Q8 | 193.70 | 54.48 | 3.56× | 4/4 |
| Q9 | 331.04 | 46.40 | 7.13× | 4/4 |
| Q10 | 473.82 | 458.35 | 1.03× | 0/4 |
| Q11 | 45.77 | 89.32 | 0.51× | 0/4 |
| Q12 | 108.07 | 40.72 | 2.65× | 4/4 |
| Q13 | 466.74 | 376.47 | 1.24× | 1/4 |
| Q14 | 156.35 | 39.23 | 3.98× | 4/4 |
| Q15 | 85.01 | 117.99 | 0.72× | 0/4 |
| Q16 | 100.05 | 73.91 | 1.35× | 4/4 |
| Q17 | 162.19 | 39.36 | 4.12× | 4/4 |
| Q18 | 237.93 | 220.40 | 1.08× | 1/4 |
| Q19 | 166.30 | 44.89 | 3.70× | 4/4 |
| Q20 | 146.76 | 157.53 | 0.93× | 0/4 |
| Q21 | 293.39 | 56.80 | 5.17× | 4/4 |
| Q22 | 107.62 | 73.89 | 1.46× | 4/4 |
| All | 3,906.05 | 2,232.78 | 1.75× | 66/88 |

Separate setup took 8.14 s and published 19.26 MiB under a 128 MiB cap.
Source Parquet over HTTP totaled 0.23 GiB off and 0.21 GiB on. Published summaries were read locally.

Four shuffled passes used four distinct parameter vectors per template. Both arms used the same Lean dispatcher and immediate rewrites, four threads, 8 GB memory and independent 4 GiB cache_httpfs instances. No background learning ran during either measurement. Setup used one original catalogue query per template and the mean off cost for each shape. It ran on a separate connection with its own cache.

The table sums request times through result fetch, including parsing, dispatch, generation checks and guard execution. Verification and setup are excluded. The on arm compared ordered rows and schema against the off arm. This diagnostic measures prebuilt serving performance.

Q11 returned 4010 total rows across the four bindings.

[Raw timings and bindings](sf1.json)
