"""Generate side-by-side DuckDB v2.0.1 vs. SummonDB physical plan comparison markdown."""
import csv
import json
import math
from pathlib import Path
from statistics import median

ROOT = Path(__file__).resolve().parents[2]
BUILD = ROOT / ".lake/build/duckdb-test"
SNAP = BUILD / "duckdb-snapshot"
OUT = Path("/Users/henneberger/.gemini/antigravity-cli/brain/7f2bf031-0af3-4a6d-a070-feca4dcb6b71/tpch-physical-plan-comparison.md")


def dump_duckdb_tree(node, indent=0, lines=None):
    if lines is None:
        lines = []
    name = node.get("name", "")
    if name in ("RESULT_COLLECTOR", "EXPLAIN_ANALYZE"):
        for c in node.get("children", []):
            dump_duckdb_tree(c, indent, lines)
        return lines
    t = node.get("timing", 0.0) * 1000.0
    act = node.get("intermediate_rows", 0)
    extra = node.get("extra_info", {})
    est = extra.get("Estimated Cardinality", "?")
    parts = []
    for k in ("Table", "Join Type", "Conditions", "Filters", "Groups", "Aggregates", "Top", "Order By"):
        if k in extra:
            v = extra[k]
            if isinstance(v, list):
                v = ", ".join(str(x) for x in v[:4])
            parts.append(f"{k}={v}")
    detail = (" | " + " ; ".join(parts)) if parts else ""
    lines.append(f"{'  '*indent}- {name} ({t:.2f}ms, act={act}, est={est}){detail}")
    for c in node.get("children", []):
        dump_duckdb_tree(c, indent + 1, lines)
    return lines


def main():
    rows = list(csv.DictReader((BUILD / "direct-results.csv").open()))
    by_q = {}
    for r in rows:
        by_q.setdefault(int(r["query"]), []).append(r)

    md = []
    md.append("# TPC-H SF1 Physical Plan Comparison: DuckDB v2.0.1 vs. SummonDB\n")
    md.append(
        "Captured on `tpch-sf1.db` (`threads=1`, read-only). "
        "Both plans run through the same DuckDB physical executor. "
        "Trees come from the untimed warmup, with saved analyzed plans as a fallback for older runs.\n"
    )

    md.append("## Summary Table (Execution Only)\n")
    md.append("| Q# | DuckDB Exec (ms) | SummonDB Exec (ms) | Speedup (Duck/Summon) | Status |")
    md.append("|---|---:|---:|---:|---|")

    exec_ratios = []
    sum_duck = sum_exec = 0.0
    passed = exec_wins = 0

    for q in range(1, 23):
        if q in by_q:
            passed += 1
            grp = by_q[q]
            duck = median(int(r["duckdb_us"]) for r in grp) / 1000.0
            exe = median(int(r["execute_us"]) for r in grp) / 1000.0
            espd = duck / max(exe, 0.001)
            exec_ratios.append(espd)
            sum_duck += duck
            sum_exec += exe
            if exe <= duck:
                exec_wins += 1
            status = "BEATS DUCKDB" if exe <= duck else ("NEAR PARITY" if exe <= 1.05 * duck else "SLOWER")
            md.append(f"| Q{q:02d} | {duck:.2f} | {exe:.2f} | {espd:.2f}x | {status} |")
        else:
            md.append(f"| Q{q:02d} | - | FAIL/TIMEOUT | - | FAIL |")

    g_exec = math.exp(sum(math.log(x) for x in exec_ratios) / len(exec_ratios)) if exec_ratios else 0.0
    md.append(
        f"\n**Totals ({passed}/22 passed):** DuckDB = `{sum_duck:.1f} ms`, "
        f"SummonDB Exec = `{sum_exec:.1f} ms` (geomean `{g_exec:.2f}x`, `{exec_wins}/{passed}` <= DuckDB).\n"
    )
    md.append("\n---\n")
    md.append("## Per-Query Physical Plans\n")

    for q in range(1, 23):
        md.append(f"### Query {q}\n")
        if q in by_q:
            grp = by_q[q]
            duck = median(int(r["duckdb_us"]) for r in grp) / 1000.0
            exe = median(int(r["execute_us"]) for r in grp) / 1000.0
            md.append(
                f"- **Execution:** DuckDB `{duck:.2f} ms` vs. SummonDB `{exe:.2f} ms` "
                f"(`{duck/max(exe,0.001):.2f}x`).\n"
            )
        else:
            md.append("- **Timings:** Failed or timed out.\n")

        reference = BUILD / f"direct-q{q}.duckdb.tree"
        if reference.exists() and reference.read_text().strip():
            md.append("#### DuckDB v2.0.1 Physical Plan\n```text")
            md.append(reference.read_text().rstrip())
        else:
            snap_data = json.loads((SNAP / f"q{q}.analyze.json").read_text())
            d_lines = []
            for root in snap_data.get("operator", []):
                dump_duckdb_tree(root, 0, d_lines)
            md.append("#### DuckDB v2.0.1 Physical Plan (saved analysis)\n```text")
            md.extend(d_lines)
        md.append("```\n")

        t_file = BUILD / f"direct-q{q}.tree"
        md.append("#### SummonDB Physical Plan (100% Lean-Planned)\n```text")
        if t_file.exists() and t_file.read_text().strip():
            md.append(t_file.read_text().rstrip())
        else:
            md.append("(no .tree plan file)")
        md.append("```\n")

    OUT.write_text("\n".join(md) + "\n")
    print(f"Wrote {OUT} ({OUT.stat().st_size} bytes)")


if __name__ == "__main__":
    main()
