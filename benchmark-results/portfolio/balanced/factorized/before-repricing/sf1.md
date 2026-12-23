# SF1 materializations off and on

Only generic join and measure factors were eligible for publication.

All 88 results matched. Total foreground time was 3.673 s off and 3.954 s on (0.93×).

| Query | Off ms | On ms | Speedup | State reads |
|---|---:|---:|---:|---:|
| Q1 | 130.96 | 17.48 | 7.49× | 4/4 |
| Q2 | 52.28 | 52.41 | 1.00× | 0/4 |
| Q3 | 140.04 | 149.84 | 0.93× | 0/4 |
| Q4 | 118.76 | 119.90 | 0.99× | 0/4 |
| Q5 | 135.52 | 136.77 | 0.99× | 0/4 |
| Q6 | 66.78 | 36.30 | 1.84× | 4/4 |
| Q7 | 153.22 | 152.31 | 1.01× | 0/4 |
| Q8 | 186.31 | 185.55 | 1.00× | 0/4 |
| Q9 | 312.86 | 312.94 | 1.00× | 0/4 |
| Q10 | 415.13 | 805.31 | 0.52× | 4/4 |
| Q11 | 43.61 | 45.71 | 0.95× | 0/4 |
| Q12 | 101.71 | 102.95 | 0.99× | 0/4 |
| Q13 | 426.07 | 428.31 | 0.99× | 0/4 |
| Q14 | 144.61 | 145.14 | 1.00× | 0/4 |
| Q15 | 80.81 | 80.95 | 1.00× | 0/4 |
| Q16 | 95.28 | 95.89 | 0.99× | 0/4 |
| Q17 | 155.80 | 155.90 | 1.00× | 0/4 |
| Q18 | 231.18 | 231.74 | 1.00× | 0/4 |
| Q19 | 160.23 | 172.18 | 0.93× | 0/4 |
| Q20 | 141.97 | 143.17 | 0.99× | 0/4 |
| Q21 | 277.78 | 280.13 | 0.99× | 0/4 |
| Q22 | 101.74 | 103.57 | 0.98× | 0/4 |
| All | 3,672.68 | 3,954.44 | 0.93× | 12/88 |

Separate setup took 1.73 s and published 26.57 MiB under a 128 MiB cap.
Source Parquet over HTTP totaled 0.23 GiB off and 0.22 GiB on. Published summaries were read locally.

Four shuffled passes used four distinct parameter vectors per template. Both arms used the same Lean dispatcher and immediate rewrites, four threads, 8 GB memory and independent 4 GiB cache_httpfs instances. No background learning ran during either measurement. Setup used one original catalogue query per template and the mean off cost for each shape. It ran on a separate connection with its own cache.

The table sums request times through result fetch, including parsing, dispatch, generation checks and guard execution. Verification and setup are excluded. The on arm compared ordered rows and schema against the off arm. This diagnostic measures prebuilt serving performance.

Q11 returned 4010 total rows across the four bindings.

[Raw timings and bindings](sf1.json)
