#!/bin/bash
set -eu
cd "$(dirname "$0")/../../.."
b="$PWD/.lake/build/duckdb-test"
mkdir -p "$b"
d="${DUCKDB_SDK:-$b/sdk}"
c++ -std=c++17 -O3 -DNDEBUG -I"$d/src/include" -I"$d/third_party/utf8proc/include" \
    tests/duckdb/prototypes/bench.cpp -L"$d" -lduckdb -Wl,-rpath,"$d" -o "$b/prototype-bench"
"$b/prototype-bench" "$@"
