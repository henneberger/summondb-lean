#!/usr/bin/env bash
# Run against the existing SF100 Iceberg fixture. Generation is a separate one-time step.
set -euo pipefail
cd "$(dirname "$0")/../.."
root=${1:-.lake/build/duckdb-test/sf100}
out=${2:-.lake/build/duckdb-test/quick-sf100}
python=${PYTHON:-.lake/build/portfolio-env/bin/python}
"$python" tests/duckdb/portfolio_balanced.py "$root" "$out" --quick --seed 20261222
"$python" tests/duckdb/portfolio_balanced_report.py "$out" "$out/report" "$root" --quick
