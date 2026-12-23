# SF1 cross-root diagnostic

This optional diagnostic requires two or more distinct consuming shapes per publication.

All 88 results matched. Total foreground time was 3.673 s off and 3.437 s on (1.07×).

| Query | Off ms | On ms | Speedup | State reads |
|---|---:|---:|---:|---:|
| Q1 | 129.88 | 133.26 | 0.97× | 0/4 |
| Q2 | 52.46 | 55.99 | 0.94× | 0/4 |
| Q3 | 143.52 | 146.14 | 0.98× | 0/4 |
| Q4 | 119.79 | 46.48 | 2.58× | 4/4 |
| Q5 | 135.16 | 61.96 | 2.18× | 4/4 |
| Q6 | 67.37 | 70.09 | 0.96× | 0/4 |
| Q7 | 152.93 | 56.25 | 2.72× | 4/4 |
| Q8 | 185.52 | 191.17 | 0.97× | 0/4 |
| Q9 | 310.73 | 320.51 | 0.97× | 0/4 |
| Q10 | 413.05 | 432.89 | 0.95× | 0/4 |
| Q11 | 43.84 | 48.35 | 0.91× | 0/4 |
| Q12 | 101.20 | 50.74 | 1.99× | 4/4 |
| Q13 | 423.25 | 367.82 | 1.15× | 1/4 |
| Q14 | 144.94 | 151.29 | 0.96× | 0/4 |
| Q15 | 80.34 | 85.78 | 0.94× | 0/4 |
| Q16 | 96.02 | 101.07 | 0.95× | 0/4 |
| Q17 | 156.33 | 159.01 | 0.98× | 0/4 |
| Q18 | 231.28 | 236.37 | 0.98× | 0/4 |
| Q19 | 161.45 | 161.96 | 1.00× | 0/4 |
| Q20 | 142.70 | 148.12 | 0.96× | 0/4 |
| Q21 | 279.04 | 288.52 | 0.97× | 0/4 |
| Q22 | 102.36 | 123.68 | 0.83× | 4/4 |
| All | 3,673.15 | 3,437.44 | 1.07× | 21/88 |

Separate setup took 1.85 s and published 0.94 MiB under a 128 MiB cap.
Source Parquet over HTTP totaled 0.23 GiB off and 0.22 GiB on. Published summaries were read locally.

Four shuffled passes used four distinct parameter vectors per template. Both arms used the same Lean dispatcher and immediate rewrites, four threads, 8 GB memory and independent 4 GiB cache_httpfs instances. No background learning ran during either measurement. Setup used one original catalogue query per template and the mean off cost for each shape. It ran on a separate connection with its own cache.

The table sums request times through result fetch, including parsing, dispatch, generation checks and guard execution. Verification and setup are excluded. The on arm compared ordered rows and schema against the off arm. This diagnostic measures prebuilt serving performance.

Q11 returned 4010 total rows across the four bindings.

[Raw timings and bindings](sf1.json)
