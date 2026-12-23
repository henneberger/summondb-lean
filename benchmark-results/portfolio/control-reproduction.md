# Standalone TPC-H on Iceberg v3

The existing local `run22` binary compared DuckDB v2.0.1 and standalone SummonDB on the same original layout with four threads and exact evidence. These are execution-only controls. Neither engine consumed portfolio state. Each query had one warmup and three measured executions with alternating engine order. Totals sum the rounded per-query medians from the console output. Interpret these independently from measurements that include SQL binding, planning, or refresh time.

| Scale | Passed | DuckDB (ms) | SummonDB (ms) |
|---|---:|---:|---:|
| [SF1](control-sf1.txt) | 22/22 | 771.81 | 682.03 |
| [SF10](control-sf10.txt) | 22/22 | 6094.10 | 5314.91 |

## Reproduction

Use the prebuilt binary and fixtures. The generated plan comparison goes to a temporary working directory. The console logs include per-query timings and acceptance tests.

```bash
cd ~/summondb-lean
set -eu
out="$PWD/benchmark-results/portfolio"
base="$PWD/.lake/build/duckdb-test"
mkdir -p "$out"
work=$(mktemp -d)

cd "$work"
mkdir -p .lake/build/duckdb-test
ln -s "$base/sdk" .lake/build/duckdb-test/sdk
export SUMMON_USE_EXACT_COUNTS=1 SUMMON_THREADS=4 SUMMON_RUNS=3
for sf in 1 10; do
  if [ "$sf" = 1 ]; then
    export SUMMON_ICEBERG_V3="$base/tpch-iceberg-v3" SUMMON_LINEITEM_ROWS=6001215
  else
    export SUMMON_ICEBERG_V3="$base/sf10-Wz6iNc/iceberg" SUMMON_LINEITEM_ROWS=59986052
  fi
  export SUMMON_ICEBERG_EVIDENCE="$SUMMON_ICEBERG_V3/catalog_evidence.json"
  "$base/run22" >"$out/control-sf$sf.txt" 2>&1
  tail -4 "$out/control-sf$sf.txt"
done
```

The following SHA-256 values identify the prebuilt binary, shared library and fixture evidence used in this run. Source correspondence of the local binary was not independently established.

```text
2a91b28191912a9a3946f64a372d45c0b7656a62b6e81b40e41938104434fd95  .lake/build/duckdb-test/run22
3a6cdbca6264639ac578f0a7ec34cc5548f4fe2094e6270c8292ca8c8e86a57f  .lake/build/duckdb-test/sdk/libduckdb.dylib
892cb5d49355a5cc46590888fe15512e26c1aa0426f7644ed80400d93626c32a  .lake/build/duckdb-test/tpch-iceberg-v3/catalog_evidence.json
29a7f2d81a9a9d291d267048025707515cb7d6638b01651ce79c6d7a356b5852  .lake/build/duckdb-test/sf10-Wz6iNc/iceberg/catalog_evidence.json
```
