# SF1 materializations off and on

Only generic join and measure factors were eligible for publication.

All 88 results matched. Total foreground time was 3.754 s off and 3.574 s on (1.05×).

| Query | Off ms | On ms | Speedup | State reads |
|---|---:|---:|---:|---:|
| Q1 | 134.49 | 17.99 | 7.48× | 4/4 |
| Q2 | 54.85 | 52.13 | 1.05× | 0/4 |
| Q3 | 142.59 | 149.40 | 0.95× | 0/4 |
| Q4 | 124.77 | 120.18 | 1.04× | 0/4 |
| Q5 | 137.27 | 135.87 | 1.01× | 0/4 |
| Q6 | 68.52 | 36.23 | 1.89× | 4/4 |
| Q7 | 152.81 | 153.02 | 1.00× | 0/4 |
| Q8 | 189.81 | 185.90 | 1.02× | 0/4 |
| Q9 | 316.18 | 313.97 | 1.01× | 0/4 |
| Q10 | 419.79 | 431.79 | 0.97× | 0/4 |
| Q11 | 46.17 | 44.28 | 1.04× | 0/4 |
| Q12 | 102.57 | 102.59 | 1.00× | 0/4 |
| Q13 | 437.92 | 424.67 | 1.03× | 0/4 |
| Q14 | 149.76 | 145.22 | 1.03× | 0/4 |
| Q15 | 81.50 | 82.03 | 0.99× | 0/4 |
| Q16 | 100.15 | 94.52 | 1.06× | 0/4 |
| Q17 | 157.68 | 154.08 | 1.02× | 0/4 |
| Q18 | 231.97 | 240.67 | 0.96× | 0/4 |
| Q19 | 157.97 | 165.48 | 0.95× | 0/4 |
| Q20 | 148.08 | 141.84 | 1.04× | 0/4 |
| Q21 | 295.54 | 280.11 | 1.06× | 0/4 |
| Q22 | 103.69 | 102.16 | 1.01× | 0/4 |
| All | 3,754.07 | 3,574.12 | 1.05× | 8/88 |

Separate setup took 1.50 s and published 9.22 MiB under a 128 MiB cap.
Source Parquet over HTTP totaled 0.23 GiB off and 0.23 GiB on. Published summaries were read locally.

Four shuffled passes used four distinct parameter vectors per template. Both arms used the same Lean dispatcher and immediate rewrites, four threads, 8 GB memory and independent 4 GiB cache_httpfs instances. No background learning ran during either measurement. Setup used one original catalogue query per template and the mean off cost for each shape. It ran on a separate connection with its own cache.

The table sums request times through result fetch, including parsing, dispatch, generation checks and guard execution. Verification and setup are excluded. The on arm compared ordered rows and schema against the off arm. This diagnostic measures prebuilt serving performance.

Q11 returned 4010 total rows across the four bindings.

[Raw timings and bindings](sf1.json)
