#!/usr/bin/env bash
# Usage: DUCKDB_DIR=/path/to/2.0.1 tests/duckdb/bench.sh
set -euo pipefail
cd "$(dirname "$0")/../.."
d=$(cd "${DUCKDB_DIR:?Set DUCKDB_DIR to the 2.0.1 SDK and CLI}" && pwd)
out=.lake/build/duckdb-test
mkdir -p "$out"
if [[ $# -ne 0 ]]; then echo "usage: tests/duckdb/bench.sh" >&2; exit 2; fi
export SUMMON_TPCH="$out/tpch-sf1.db"
if [[ ! -f "$SUMMON_TPCH" ]]; then
    tmp=$(mktemp -d "$out/dbgen.XXXXXX")
    "$d/duckdb" -no-agent -bail "$tmp/tpch.db" -c 'LOAD tpch; SET threads=4; CALL dbgen(sf=1); CHECKPOINT;'
    mv "$tmp/tpch.db" "$SUMMON_TPCH"
    rmdir "$tmp"
fi
tests/duckdb/run.sh
python3 tests/duckdb/report.py "$out/direct-results.csv"
