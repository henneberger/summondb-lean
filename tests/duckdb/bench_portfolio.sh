#!/usr/bin/env bash
# Pass the original-layout SF1 and SF10 fixture directories and a report directory.
set -euo pipefail
if [[ $# != 3 ]]; then
    echo "usage: $0 sf1_fixture sf10_fixture output_directory" >&2
    exit 2
fi
sf1=$(cd "$1" && pwd)
sf10=$(cd "$2" && pwd)
mkdir -p "$3"
results=$(cd "$3" && pwd)
cd "$(dirname "$0")/../.."
python=${PYTHON:-python3}
targets=(SummonPortfolio SummonDB.Rules.Aggregate.GroupedPartial SummonDB.Tests.IcebergGeneration icebergPortfolio)
if [[ $(uname) == Darwin ]]; then
    lake build "${targets[@]}"
else
    # The Lean 4.19 macOS linker requires -no_data_const.
    mkdir -p .lake/build
    sed '/^moreLinkArgs = .*no_data_const/d' lakefile.toml > .lake/build/portfolio.toml
    lake -f .lake/build/portfolio.toml build "${targets[@]}"
fi
"$python" tests/duckdb/portfolio_test.py "$sf1" | tee "$results/transitions.txt"
for scale in 1 10; do
    fixture="$sf1"
    if [[ $scale == 10 ]]; then fixture="$sf10"; fi
    "$python" tests/duckdb/portfolio.py "$fixture" --output "$results/sf$scale-joint.json"
    "$python" tests/duckdb/portfolio.py "$fixture" --independent --output "$results/sf$scale-independent.json"
done
"$python" tests/duckdb/portfolio_report.py "$results"
