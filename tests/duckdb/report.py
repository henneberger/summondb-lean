"""Summarize successful fresh executions. Phase medians need not add to the total."""
import csv
from statistics import median
import sys

with open(sys.argv[1]) as file:
    rows = list(csv.DictReader(file))
by_query = {q: [r for r in rows if int(r["query"]) == q] for q in range(1, 23)}
runs = len(by_query[1])
if not runs or any(sorted(int(r["run"]) for r in group) != list(range(1, runs + 1))
                   for group in by_query.values()):
    raise SystemExit("incomplete benchmark")
wins = 0
print(f"SF1, one thread, median of {runs} fresh runs (ms)")
print("     DuckDB   Direct     Bind     Plan    Lower  Execute  Speedup")
for q, group in by_query.items():
    values = [median(int(r[k + "_us"]) for r in group) / 1000
              for k in ("duckdb", "direct", "bind", "plan", "lower", "execute")]
    wins += values[0] > values[1]
    print(f"Q{q:02}", *(f"{v:8.2f}" for v in values), f"{values[0]/values[1]:7.2f}x")
print(f"{wins}/22 faster end to end")
