"""Inspect the bound, normalized and executed plans captured by bench.sh."""
import argparse
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("query", type=int, choices=range(1,23))
args = parser.parse_args()
root = Path(__file__).resolve().parents[2] / ".lake/build/duckdb-test"
for stage in ("bound", "input", "stats", "selected", "physical"):
    print(stage.upper())
    print((root / f"direct-q{args.query}.{stage}").read_text())
