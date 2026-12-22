#!/usr/bin/env bash
# Run a prebuilt physical benchmark executable against one prepared scale.
set -euo pipefail
if [[ $# != 3 || ! $3 =~ ^[1-9][0-9]*$ ]]; then
    echo "usage: $0 BENCHMARK_EXECUTABLE FIXTURE_ROOT INTEGER_SCALE" >&2
    exit 2
fi
repo=$(cd "$(dirname "$0")/../../.." && pwd)
exe=$(cd "$(dirname "$1")" && pwd)/$(basename "$1")
root=$(cd "$2" && pwd)
sf=$3
sdk=${DUCKDB_DIR:-$repo/.lake/build/duckdb-test/sdk}
sdk=$(cd "$sdk" && pwd)
db="$root/tpch-sf$sf.db"
rows=$("$sdk/duckdb" -no-agent -readonly -csv -noheader "$db" -c "SELECT count(*) FROM lineitem")
python3 - "$root" "$rows" <<'PY'
import json, sys
from pathlib import Path
root = Path(sys.argv[1])
for name in ("iceberg", "sorted", "yearly"):
    catalog = json.loads((root / name / "catalog_evidence.json").read_text())
    if catalog["lineitem"]["total_records"] != int(sys.argv[2]):
        raise SystemExit(f"Unexpected lineitem count in {name}")
    for table in ("orders", "lineitem", "supplier", "nation", "region", "customer", "part", "partsupp"):
        record = catalog[table]
        metadata = json.loads((root / name / record["metadata_file"]).read_text())
        if metadata["current-snapshot-id"] != record["snapshot_id"]:
            raise SystemExit(f"Unexpected snapshot for {name}/{table}")
PY
run=$(mktemp -d "$root/run-XXXXXX")
echo "$run"
cd "$run"
mkdir -p .lake/build/duckdb-test
ln -s "$sdk" .lake/build/duckdb-test/sdk
export SUMMON_THREADS=4 SUMMON_RUNS=2
unset SUMMON_TPCH SUMMON_ICEBERG_V3 SUMMON_ICEBERG_EVIDENCE SUMMON_USE_EXACT_COUNTS SUMMON_ICEBERG_PERSPECTIVES
SUMMON_TPCH="$db" "$exe" 2>&1 | tee native.log
export SUMMON_ICEBERG_V3="$root/iceberg" SUMMON_ICEBERG_LAYOUTS=1
if [[ -f "$root/layouts.tsv" ]]; then
    export SUMMON_ICEBERG_PERSPECTIVES="$root/layouts.tsv"
fi
export SUMMON_ICEBERG_EVIDENCE="$root/iceberg/catalog_evidence.json"
export SUMMON_ICEBERG_REPORT="$run/iceberg.md" SUMMON_USE_EXACT_COUNTS=1
"$exe" 2>&1 | tee iceberg.log
cd "$repo"
python3 tests/duckdb/prototypes/chart.py "$run" --scale "$sf" --lineitem-rows "$rows"
