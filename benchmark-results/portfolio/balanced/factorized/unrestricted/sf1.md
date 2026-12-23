# SF1 materializations off and on

All 88 results matched. Total foreground time was 3.722 s off and 1.727 s on (2.16×).

| Query | Off ms | On ms | Speedup | State reads |
|---|---:|---:|---:|---:|
| Q1 | 132.02 | 15.10 | 8.75× | 4/4 |
| Q2 | 52.27 | 26.55 | 1.97× | 4/4 |
| Q3 | 142.94 | 34.51 | 4.14× | 4/4 |
| Q4 | 120.91 | 9.02 | 13.40× | 4/4 |
| Q5 | 138.19 | 25.95 | 5.33× | 4/4 |
| Q6 | 67.92 | 17.12 | 3.97× | 4/4 |
| Q7 | 156.44 | 16.92 | 9.24× | 4/4 |
| Q8 | 188.48 | 23.64 | 7.97× | 4/4 |
| Q9 | 315.93 | 16.34 | 19.33× | 4/4 |
| Q10 | 410.17 | 473.00 | 0.87× | 0/4 |
| Q11 | 43.72 | 60.68 | 0.72× | 0/4 |
| Q12 | 103.23 | 11.20 | 9.21× | 4/4 |
| Q13 | 437.17 | 349.90 | 1.25× | 1/4 |
| Q14 | 147.66 | 10.04 | 14.71× | 4/4 |
| Q15 | 82.17 | 119.67 | 0.69× | 0/4 |
| Q16 | 96.46 | 44.08 | 2.19× | 4/4 |
| Q17 | 159.18 | 10.42 | 15.28× | 4/4 |
| Q18 | 235.22 | 210.61 | 1.12× | 1/4 |
| Q19 | 160.22 | 16.23 | 9.87× | 4/4 |
| Q20 | 144.32 | 164.75 | 0.88× | 0/4 |
| Q21 | 280.05 | 26.11 | 10.73× | 4/4 |
| Q22 | 106.86 | 44.73 | 2.39× | 4/4 |
| All | 3,721.55 | 1,726.58 | 2.16× | 66/88 |

Separate setup took 8.33 s and published 19.26 MiB under a 128 MiB cap.
Source Parquet over HTTP totaled 0.23 GiB off and 0.21 GiB on. Published summaries were read locally.

Four shuffled passes used four distinct parameter vectors per template. Both arms used the same Lean dispatcher and immediate rewrites, four threads, 8 GB memory and independent 4 GiB cache_httpfs instances. No background learning ran during either measurement. Setup used one original catalogue query per template and the mean off cost for each shape. It ran on a separate connection with its own cache.

The table sums request times through result fetch, including parsing, dispatch, generation checks and guard execution. Verification and setup are excluded. The on arm compared ordered rows and schema against the off arm. This diagnostic measures prebuilt serving performance.

Q11 returned 4010 total rows across the four bindings.

[Raw timings and bindings](sf1.json)
