#!/usr/bin/env bash
# Usage: DUCKDB_DIR=/path/to/2.0.1 tests/duckdb/bench_iceberg.sh
set -euo pipefail
cd "$(dirname "$0")/../.."
d=$(cd "${DUCKDB_DIR:?Set DUCKDB_DIR to the 2.0.1 SDK and CLI}" && pwd)
out=.lake/build/duckdb-test
mkdir -p "$out"
fixture="$out/tpch-iceberg-v3"
evidence="$fixture/catalog_evidence.json"

if [[ ! -f "$evidence" ]]; then
    if [[ ! -f "$out/tpch-sf1.db" ]]; then
        tmp=$(mktemp -d "$out/dbgen.XXXXXX")
        "$d/duckdb" -no-agent -bail "$tmp/tpch.db" -c 'LOAD tpch; SET threads=4; CALL dbgen(sf=1); CHECKPOINT;'
        mv "$tmp/tpch.db" "$out/tpch-sf1.db"
        rmdir "$tmp"
    fi
    python3 tests/duckdb/make_iceberg_v3.py \
        --duckdb "$d/duckdb" \
        --tpch-db "$out/tpch-sf1.db" \
        --out-dir "$fixture"
fi

export SUMMON_ICEBERG_V3="$fixture"
export SUMMON_ICEBERG_EVIDENCE="$evidence"
export SUMMON_USE_EXACT_COUNTS=1
tests/duckdb/run.sh
