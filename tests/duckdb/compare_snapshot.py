"""Snapshot DuckDB v2.0.1 TPC-H physical plans and compare apples-to-apples against SummonDB."""
import argparse
import csv
import json
import math
import os
import subprocess
from pathlib import Path
from statistics import median


ROOT = Path(__file__).resolve().parents[2]
BUILD_DIR = ROOT / ".lake/build/duckdb-test"
SNAP_DIR = BUILD_DIR / "duckdb-snapshot"
DB_PATH = BUILD_DIR / "tpch-sf1.db"


def refresh_snapshot(duckdb_bin: str) -> None:
    SNAP_DIR.mkdir(parents=True, exist_ok=True)
    res = subprocess.run(
        [duckdb_bin, "-readonly", "-json", str(DB_PATH),
         "LOAD tpch; SELECT query_nr, query FROM tpch_queries() ORDER BY 1;"],
        capture_output=True, text=True, check=True,
    )
    queries = json.loads(res.stdout)
    for q in queries:
        nr = q["query_nr"]
        sql = q["query"].strip()
        (SNAP_DIR / f"q{nr}.sql").write_text(sql + "\n")

        p_txt = subprocess.run(
            [duckdb_bin, "-readonly", "-noheader", "-list", str(DB_PATH),
             f"SET threads=1; SET explain_output='PHYSICAL_ONLY'; EXPLAIN {sql}"],
            capture_output=True, text=True, check=True,
        )
        txt = p_txt.stdout
        if txt.startswith("physical_plan|"):
            txt = txt[len("physical_plan|"):]
        (SNAP_DIR / f"q{nr}.physical.txt").write_text(txt)

        p_json = subprocess.run(
            [duckdb_bin, "-readonly", "-noheader", "-list", str(DB_PATH),
             f"SET threads=1; EXPLAIN (ANALYZE, FORMAT JSON) {sql}"],
            capture_output=True, text=True, check=True,
        )
        jtxt = p_json.stdout
        if jtxt.startswith("analyzed_plan|"):
            jtxt = jtxt[len("analyzed_plan|"):]
        (SNAP_DIR / f"q{nr}.analyze.json").write_text(jtxt)
    print(f"Snapshotted {len(queries)} DuckDB physical plans into {SNAP_DIR}")


def count_duckdb_ops(analyze_path: Path) -> dict:
    data = json.loads(analyze_path.read_text())
    counts = {"scans": 0, "joins": 0, "topn": 0, "perfect_agg": 0, "cte": 0, "sum_ms": 0.0}

    def walk(node):
        name = node.get("name", "")
        if name not in ("RESULT_COLLECTOR", "EXPLAIN_ANALYZE"):
            counts["sum_ms"] += node.get("timing", 0.0) * 1000.0
            if name == "SEQ_SCAN":
                counts["scans"] += 1
            elif "JOIN" in name:
                counts["joins"] += 1
            elif name == "TOP_N":
                counts["topn"] += 1
            elif name == "PERFECT_HASH_GROUP_BY":
                counts["perfect_agg"] += 1
            elif name == "CTE":
                counts["cte"] += 1
        for c in node.get("children", []):
            walk(c)

    for root in data.get("operator", []):
        walk(root)
    return counts


def compare(csv_path: Path) -> None:
    if not csv_path.exists():
        raise SystemExit(f"Missing {csv_path}")
    rows = list(csv.DictReader(csv_path.open()))
    by_q = {}
    for r in rows:
        by_q.setdefault(int(r["query"]), []).append(r)

    print("Q#   | DuckDB   Direct |   Plan  Execute | ExecSpd TotSpd | DuckOps(S/J/T)  DirectOps(H/L)")
    print("-" * 96)
    exec_wins = 0
    tot_wins = 0
    exec_ratios = []
    tot_ratios = []
    sum_duck = 0.0
    sum_direct = 0.0
    sum_exec = 0.0
    passed = 0

    for q in range(1, 23):
        snap_ops = count_duckdb_ops(SNAP_DIR / f"q{q}.analyze.json") if (SNAP_DIR / f"q{q}.analyze.json").exists() else {}
        d_ops = f"{snap_ops.get('scans',0)}/{snap_ops.get('joins',0)}/{snap_ops.get('topn',0)}"
        if q not in by_q:
            print(f"Q{q:02d}  | {snap_ops.get('sum_ms',0):7.2f}     FAIL |       -        - |       -      - | {d_ops:<15s} -")
            continue
        passed += 1
        grp = by_q[q]
        duck = median(int(r["duckdb_us"]) for r in grp) / 1000.0
        direct = median(int(r["direct_us"]) for r in grp) / 1000.0
        plan = median(int(r["plan_us"]) for r in grp) / 1000.0
        exe = median(int(r["execute_us"]) for r in grp) / 1000.0
        hashes = int(grp[0]["hashes"])
        loops = int(grp[0]["loops"])
        exec_spd = duck / max(exe, 0.001)
        tot_spd = duck / max(direct, 0.001)
        if exe <= duck:
            exec_wins += 1
        if direct <= duck:
            tot_wins += 1
        exec_ratios.append(exec_spd)
        tot_ratios.append(tot_spd)
        sum_duck += duck
        sum_direct += direct
        sum_exec += exe
        print(
            f"Q{q:02d}  | {duck:7.2f}  {direct:7.2f} | {plan:7.2f}  {exe:7.2f} | "
            f"{exec_spd:6.2f}x {tot_spd:5.2f}x | {d_ops:<15s} {hashes}/{loops}"
        )

    print("-" * 96)
    g_exec = math.exp(sum(math.log(x) for x in exec_ratios) / len(exec_ratios)) if exec_ratios else 0.0
    g_tot = math.exp(sum(math.log(x) for x in tot_ratios) / len(tot_ratios)) if tot_ratios else 0.0
    print(
        f"Passed: {passed}/22 | Exec <= DuckDB: {exec_wins}/{passed} (geomean {g_exec:.2f}x) | "
        f"Total <= DuckDB: {tot_wins}/{passed} (geomean {g_tot:.2f}x)"
    )
    print(f"Total time across {passed} queries: DuckDB={sum_duck:.1f}ms, DirectExec={sum_exec:.1f}ms, DirectTotal={sum_direct:.1f}ms")


def main() -> None:
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--refresh", action="store_true", help="Re-capture DuckDB v2.0.1 snapshots")
    p.add_argument("--csv", type=Path, default=BUILD_DIR / "direct-results.csv")
    args = p.parse_args()
    if args.refresh:
        duckdb_dir = os.environ.get("DUCKDB_DIR", "/tmp/summon201")
        refresh_snapshot(str(Path(duckdb_dir) / "duckdb"))
    compare(args.csv)


if __name__ == "__main__":
    main()
