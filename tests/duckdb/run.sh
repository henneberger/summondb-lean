#!/usr/bin/env bash
# DUCKDB_DIR contains DuckDB v2.0.1 src/include and the matching shared library.
set -eu
cd "$(dirname "$0")/../.."
d=$(cd "${DUCKDB_DIR:?Set DUCKDB_DIR to the DuckDB 2.0.1 SDK}" && pwd)
lake build SummonDB.Optimizer.Pipeline.Optimize SummonDB.DAG.Compaction.Dense
lean_root=$(lean --print-prefix)
out=.lake/build/duckdb-test
mkdir -p "$out"
"${CXX:-c++}" -std=c++17 -DNDEBUG -shared -fPIC tests/duckdb/test.cpp \
  -I"$lean_root/include" -I"$d/src/include" -I"$d/third_party/utf8proc/include" \
  -L"$d" -Wl,-rpath,"$d" -lduckdb \
  -L"$lean_root/lib/lean" -Wl,-rpath,"$lean_root/lib/lean" -lleanshared -o "$out/test.so"
lake env lean --load-dynlib="$out/test.so" --run tests/duckdb/Main.lean
