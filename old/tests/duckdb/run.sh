#!/usr/bin/env bash
# DUCKDB_DIR contains DuckDB v2.0.1 src/include and the matching shared library.
set -eu
cd "$(dirname "$0")/../.."
d=$(cd "${DUCKDB_DIR:?Set DUCKDB_DIR to the DuckDB 2.0.1 SDK}" && pwd)
python3 tests/duckdb/operators.py "$d"
lean_root=$(lean --print-prefix)
out=.lake/build/duckdb-test
mkdir -p "$out"
flags=(-std=c++17 -O2 -DNDEBUG -fPIC \
  -I"$lean_root/include" -I"$d/src/include" -I"$d/third_party/utf8proc/include")
"${CXX:-c++}" "${flags[@]}" -c tests/duckdb/candidate.cpp -o "$out/candidate.o"
nm -u "$out/candidate.o" | c++filt > "$out/candidate.symbols"
python3 tests/duckdb/audit.py "$out/candidate.symbols"
"${CXX:-c++}" "${flags[@]}" -c tests/duckdb/test.cpp -o "$out/test.o"
ln -sfn "$d" "$out/sdk"
# Lake does not track objects supplied as link arguments.
if [[ -f .lake/build/bin/duckdbTest ]]; then mv .lake/build/bin/duckdbTest "$out/previous"; fi
# Include these targets only when running this integration.
cat lakefile.toml tests/duckdb/targets.toml > "$out/lakefile.toml"
lake -f "$out/lakefile.toml" build DuckDBTest.PhysicalTests DuckDBTest.CatalogTests duckdbTest
.lake/build/bin/duckdbTest
