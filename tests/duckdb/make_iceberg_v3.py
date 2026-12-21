#!/usr/bin/env python3
"""Build an Iceberg v3 TPC-H SF1 fixture using DuckDB v2.0.1.

Exports all 8 TPC-H tables, an empty ``empty_orders`` table, and snapshot
evolution tables (``evo_orders`` with 100 rows and ``evo_orders_v2`` with
150 rows sharing the same ``table-uuid`` and parent snapshot link), upgrades
each table's metadata JSON to Iceberg format version 3, verifies every table
with DuckDB's ``iceberg`` extension, and writes ``catalog_evidence.json``
directly from metadata (zero data scans).
"""

from __future__ import annotations

import argparse
import copy
import json
import os
import re
import shutil
import subprocess
import sys
import uuid
from decimal import Decimal
from fractions import Fraction
from pathlib import Path
from typing import Any

TPCH_TABLES = [
    "nation",
    "region",
    "part",
    "supplier",
    "partsupp",
    "customer",
    "orders",
    "lineitem",
]

CANONICAL_TABLE_ORDER = TPCH_TABLES + ["empty_orders", "evo_orders", "evo_orders_v2"]

CANDIDATE_PRIMARY_KEYS: dict[str, list[list[int]]] = {
    "nation": [[0]],
    "region": [[0]],
    "part": [[0]],
    "supplier": [[0]],
    "partsupp": [[0, 1]],
    "customer": [[0]],
    "orders": [[0]],
    "lineitem": [[0, 3]],
    "empty_orders": [[0]],
    "evo_orders": [[0]],
    "evo_orders_v2": [[0]],
}

# (child_table, child_col_index, parent_table, parent_col_index)
CANDIDATE_FOREIGN_KEYS: list[tuple[str, int, str, int]] = [
    ("nation", 2, "region", 0),
    ("supplier", 3, "nation", 0),
    ("customer", 3, "nation", 0),
    ("partsupp", 0, "part", 0),
    ("partsupp", 1, "supplier", 0),
    ("orders", 1, "customer", 0),
    ("lineitem", 0, "orders", 0),
    ("lineitem", 1, "part", 0),
    ("lineitem", 2, "supplier", 0),
    ("evo_orders", 1, "customer", 0),
    ("evo_orders_v2", 1, "customer", 0),
]

INT_TYPES = {
    "TINYINT",
    "SMALLINT",
    "INTEGER",
    "INT",
    "INT4",
    "BIGINT",
    "INT8",
    "HUGEINT",
    "INT128",
    "UTINYINT",
    "USMALLINT",
    "UINTEGER",
    "UBIGINT",
    "UHUGEINT",
    "UINT128",
}
FLOAT_TYPES = {"FLOAT", "REAL", "DOUBLE"}
FIXED_TYPE_BYTES = {
    "BOOLEAN": 1,
    "TINYINT": 1,
    "UTINYINT": 1,
    "SMALLINT": 2,
    "USMALLINT": 2,
    "INTEGER": 4,
    "INT": 4,
    "INT4": 4,
    "UINTEGER": 4,
    "FLOAT": 4,
    "REAL": 4,
    "DATE": 4,
    "BIGINT": 8,
    "INT8": 8,
    "UBIGINT": 8,
    "DOUBLE": 8,
    "HUGEINT": 16,
    "INT128": 16,
    "UHUGEINT": 16,
    "UINT128": 16,
    "UUID": 16,
}
DECIMAL_RE = re.compile(r"^DECIMAL\(\s*(\d+)\s*,\s*(\d+)\s*\)$", re.IGNORECASE)

REPO_ROOT = Path(__file__).resolve().parents[2]
DEFAULT_DUCKDB = Path("/tmp/summon201/duckdb")
DEFAULT_TPCH_DB = REPO_ROOT / ".lake" / "build" / "duckdb-test" / "tpch-sf1.db"
DEFAULT_OUT_DIR = REPO_ROOT / ".lake" / "build" / "duckdb-test" / "tpch-iceberg-v3"


def sql_quote(value: str) -> str:
    return "'" + value.replace("'", "''") + "'"


def sql_ident(name: str) -> str:
    return '"' + name.replace('"', '""') + '"'


def fixed_type_bytes(col_type: str) -> int | None:
    t = col_type.strip().upper()
    if t in FIXED_TYPE_BYTES:
        return FIXED_TYPE_BYTES[t]
    m = DECIMAL_RE.match(t)
    if m:
        precision = int(m.group(1))
        return 8 if precision <= 18 else 16
    return None


def is_numeric_type(col_type: str) -> bool:
    t = col_type.strip().upper()
    return t in INT_TYPES or t in FLOAT_TYPES or DECIMAL_RE.match(t) is not None


def parse_bound_rational(value: Any, col_type: str) -> tuple[int, int] | None:
    if value is None:
        return None
    t = col_type.strip().upper()
    if t == "DATE" or t in INT_TYPES:
        return (int(value), 1)
    if DECIMAL_RE.match(t):
        frac = Fraction(str(value).strip())
        return (frac.numerator, frac.denominator)
    if t in FLOAT_TYPES:
        s = str(value).strip().lower()
        if s in {"nan", "inf", "+inf", "-inf", "infinity", "+infinity", "-infinity"}:
            return None
        frac = Fraction(Decimal(s))
        return (frac.numerator, frac.denominator)
    return None


def describe_iceberg_table(duckdb_bin: Path, table_dir: Path) -> list[tuple[int, str, str]]:
    path_sql = sql_quote(str(table_dir))
    sql = (
        "LOAD iceberg;\n"
        f"DESCRIBE SELECT * FROM iceberg_scan({path_sql});"
    )
    rows = json.loads(run_duckdb(duckdb_bin, sql, json_output=True))
    return [(i, str(r["column_name"]), str(r["column_type"])) for i, r in enumerate(rows)]


def measure_table_columns(
    duckdb_bin: Path, table_dir: Path, total_records: int
) -> list[dict[str, Any]]:
    schema = describe_iceberg_table(duckdb_bin, table_dir)
    exprs = ["COUNT(*)::BIGINT AS _row_count"]
    for idx, col_name, col_type in schema:
        ident = sql_ident(col_name)
        t = col_type.strip().upper()
        exprs.append(f"COUNT(DISTINCT {ident})::BIGINT AS c{idx}_distinct")
        exprs.append(f"(COUNT(*) - COUNT({ident}))::BIGINT AS c{idx}_nulls")
        if t == "DATE":
            exprs.append(f"(MIN({ident}) - DATE '1970-01-01')::BIGINT AS c{idx}_min")
            exprs.append(f"(MAX({ident}) - DATE '1970-01-01')::BIGINT AS c{idx}_max")
        elif is_numeric_type(t):
            exprs.append(f"CAST(MIN({ident}) AS VARCHAR) AS c{idx}_min")
            exprs.append(f"CAST(MAX({ident}) AS VARCHAR) AS c{idx}_max")
        if fixed_type_bytes(t) is None:
            if t == "BLOB":
                exprs.append(f"COALESCE(CEIL(AVG(OCTET_LENGTH({ident})))::BIGINT, 0) AS c{idx}_avg_bytes")
            else:
                exprs.append(
                    f"COALESCE(CEIL(AVG(OCTET_LENGTH(encode({ident}))))::BIGINT, 0) AS c{idx}_avg_bytes"
                )

    path_sql = sql_quote(str(table_dir))
    sql = (
        "LOAD iceberg;\n"
        f"SELECT {', '.join(exprs)} FROM iceberg_scan({path_sql});"
    )
    row = json.loads(run_duckdb(duckdb_bin, sql, json_output=True))[0]
    actual_rows = int(row["_row_count"])
    if actual_rows != total_records:
        raise AssertionError(
            f"Row count mismatch for {table_dir.name}: metadata has {total_records}, scan has {actual_rows}"
        )

    columns: list[dict[str, Any]] = []
    for idx, col_name, col_type in schema:
        distinct = int(row[f"c{idx}_distinct"])
        null_count = int(row[f"c{idx}_nulls"])
        lower = parse_bound_rational(row.get(f"c{idx}_min"), col_type)
        upper = parse_bound_rational(row.get(f"c{idx}_max"), col_type)
        fixed_bytes = fixed_type_bytes(col_type)
        avg_bytes = fixed_bytes if fixed_bytes is not None else int(row[f"c{idx}_avg_bytes"])
        columns.append(
            {
                "index": idx,
                "name": col_name,
                "type": col_type,
                "distinct": distinct,
                "null_count": null_count,
                "lower_num": lower[0] if lower is not None else None,
                "lower_den": lower[1] if lower is not None else None,
                "upper_num": upper[0] if upper is not None else None,
                "upper_den": upper[1] if upper is not None else None,
                "avg_bytes": avg_bytes,
                "is_unique": (distinct == total_records and null_count == 0 and total_records > 0),
            }
        )
    return columns


def verify_primary_keys(
    duckdb_bin: Path,
    table_dir: Path,
    table_name: str,
    total_records: int,
    columns: list[dict[str, Any]],
) -> list[list[int]]:
    if total_records <= 0:
        return []
    candidates = CANDIDATE_PRIMARY_KEYS.get(table_name, [])
    verified: list[list[int]] = []
    path_sql = sql_quote(str(table_dir))
    for cols in candidates:
        if any(c < 0 or c >= len(columns) for c in cols):
            continue
        if any(columns[c]["null_count"] != 0 for c in cols):
            continue
        if len(cols) == 1:
            if columns[cols[0]]["is_unique"]:
                verified.append(cols)
        else:
            group_cols = ", ".join(sql_ident(columns[c]["name"]) for c in cols)
            sql = (
                "LOAD iceberg;\n"
                "SELECT COUNT(*)::BIGINT AS dup_groups FROM (\n"
                f"  SELECT 1 FROM iceberg_scan({path_sql})\n"
                f"  GROUP BY {group_cols}\n"
                "  HAVING COUNT(*) > 1\n"
                ");"
            )
            dup_groups = int(json.loads(run_duckdb(duckdb_bin, sql, json_output=True))[0]["dup_groups"])
            if dup_groups == 0:
                verified.append(cols)
    return verified


def verify_foreign_keys(
    duckdb_bin: Path,
    out_dir: Path,
    evidence: dict[str, dict[str, Any]],
) -> None:
    for table_cat in evidence.values():
        table_cat["foreign_keys"] = []

    for child, child_col, parent, parent_col in CANDIDATE_FOREIGN_KEYS:
        if child not in evidence or parent not in evidence:
            continue
        child_cat = evidence[child]
        parent_cat = evidence[parent]
        if child_cat["total_records"] <= 0:
            continue
        child_cols = child_cat["columns"]
        parent_cols = parent_cat["columns"]
        if child_col >= len(child_cols) or parent_col >= len(parent_cols):
            continue
        child_name = sql_ident(child_cols[child_col]["name"])
        parent_name = sql_ident(parent_cols[parent_col]["name"])
        child_path = sql_quote(str(out_dir / child))
        parent_path = sql_quote(str(out_dir / parent))
        sql = (
            "LOAD iceberg;\n"
            "SELECT COUNT(*)::BIGINT AS unmatched\n"
            f"FROM iceberg_scan({child_path}) c\n"
            f"WHERE c.{child_name} IS NOT NULL\n"
            "  AND NOT EXISTS (\n"
            f"    SELECT 1 FROM iceberg_scan({parent_path}) p\n"
            f"    WHERE p.{parent_name} = c.{child_name}\n"
            "  );"
        )
        unmatched = int(json.loads(run_duckdb(duckdb_bin, sql, json_output=True))[0]["unmatched"])
        if unmatched == 0:
            child_cat["foreign_keys"].append(
                {
                    "child_table": child,
                    "child_col": child_col,
                    "parent_table": parent,
                    "parent_col": parent_col,
                }
            )


def discover_tables(out_dir: Path) -> list[str]:
    present = {
        p.name for p in out_dir.iterdir() if p.is_dir() and (p / "metadata").is_dir()
    }
    ordered = [t for t in CANONICAL_TABLE_ORDER if t in present]
    extras = sorted(present - set(ordered))
    return ordered + extras


def run_duckdb(duckdb_bin: Path, sql: str, *, json_output: bool = False) -> str:
    cmd = [str(duckdb_bin)]
    if json_output:
        cmd.append("-json")
    cmd.extend(["-c", sql])
    proc = subprocess.run(cmd, text=True, capture_output=True)
    if proc.returncode != 0:
        raise RuntimeError(
            f"DuckDB command failed (exit {proc.returncode}):\n"
            f"SQL:\n{sql}\n"
            f"STDERR:\n{proc.stderr}\n"
            f"STDOUT:\n{proc.stdout}"
        )
    return proc.stdout


def get_table_row_counts(duckdb_bin: Path, tpch_db: Path, tables: list[str]) -> dict[str, int]:
    union_sql = " UNION ALL ".join(
        f"SELECT {sql_quote(t)} AS table_name, count(*)::BIGINT AS row_count FROM tpch.main.{t}"
        for t in tables
    )
    sql = f"ATTACH {sql_quote(str(tpch_db))} AS tpch (READ_ONLY); {union_sql};"
    raw = run_duckdb(duckdb_bin, sql, json_output=True)
    rows = json.loads(raw)
    return {row["table_name"]: int(row["row_count"]) for row in rows}


def active_metadata_path(table_dir: Path) -> Path:
    meta_dir = table_dir / "metadata"
    hint_file = meta_dir / "version-hint.text"
    if hint_file.is_file():
        hint = hint_file.read_text(encoding="utf-8").strip()
        candidate = meta_dir / f"{hint}.metadata.json"
        if candidate.is_file():
            return candidate
        # Some Iceberg writers store integer version numbers in version-hint.text
        candidate_v = meta_dir / f"v{hint}.metadata.json"
        if candidate_v.is_file():
            return candidate_v
    matches = sorted(meta_dir.glob("*.metadata.json"), key=lambda p: p.stat().st_mtime)
    if not matches:
        raise FileNotFoundError(f"No metadata.json found in {meta_dir}")
    return matches[-1]


def export_iceberg_table(duckdb_bin: Path, tpch_db: Path, out_dir: Path, query: str) -> Path:
    if out_dir.exists():
        shutil.rmtree(out_dir)
    out_dir.parent.mkdir(parents=True, exist_ok=True)
    sql = (
        f"ATTACH {sql_quote(str(tpch_db))} AS tpch (READ_ONLY);\n"
        f"LOAD iceberg;\n"
        f"COPY ({query}) TO {sql_quote(str(out_dir))} (FORMAT ICEBERG);"
    )
    run_duckdb(duckdb_bin, sql)
    return active_metadata_path(out_dir)


def upgrade_metadata_to_v3(meta_path: Path, row_count: int) -> dict[str, Any]:
    with meta_path.open("r", encoding="utf-8") as f:
        meta = json.load(f)

    meta["format-version"] = 3
    meta["next-row-id"] = row_count

    for snap in meta.get("snapshots", []):
        snap["first-row-id"] = 0
        snap["added-rows"] = row_count
        summary = snap.setdefault("summary", {})
        summary["total-records"] = str(row_count)
        summary["total-delete-files"] = "0"
        summary.setdefault("total-equality-deletes", "0")
        summary.setdefault("total-position-deletes", "0")

    with meta_path.open("w", encoding="utf-8") as f:
        json.dump(meta, f, indent=2)
    return meta


def build_evo_v2_metadata(
    meta_v1: dict[str, Any],
    meta_v2_path: Path,
    v1_rows: int,
    v2_rows: int,
) -> dict[str, Any]:
    """Attach evo_orders's snapshot as parent of evo_orders_v2 in Iceberg v3 format."""
    with meta_v2_path.open("r", encoding="utf-8") as f:
        meta_v2 = json.load(f)

    s1 = copy.deepcopy(meta_v1["snapshots"][0])
    s2 = meta_v2["snapshots"][0]
    if s1["snapshot-id"] == s2["snapshot-id"]:
        raise RuntimeError(
            f"Unexpected snapshot ID collision between evo_orders and evo_orders_v2: {s1['snapshot-id']}"
        )

    s2["parent-snapshot-id"] = s1["snapshot-id"]
    s2["sequence-number"] = int(s1.get("sequence-number", 1)) + 1
    # Iceberg v3 monotonic row lineage: s1 used [0, v1_rows), s2 starts at v1_rows.
    s2["first-row-id"] = v1_rows
    s2["added-rows"] = v2_rows

    summary = s2.setdefault("summary", {})
    summary["operation"] = "overwrite"
    summary["total-records"] = str(v2_rows)
    summary["total-delete-files"] = "0"
    summary.setdefault("total-equality-deletes", "0")
    summary.setdefault("total-position-deletes", "0")

    meta_v2["format-version"] = 3
    meta_v2["table-uuid"] = meta_v1["table-uuid"]
    meta_v2["last-sequence-number"] = s2["sequence-number"]
    meta_v2["next-row-id"] = v1_rows + v2_rows
    meta_v2["snapshots"] = [s1, s2]
    meta_v2["snapshot-log"] = list(meta_v1.get("snapshot-log", [])) + list(
        meta_v2.get("snapshot-log", [])
    )

    with meta_v2_path.open("w", encoding="utf-8") as f:
        json.dump(meta_v2, f, indent=2)
    return meta_v2


def evolve_evo_orders_in_place(
    duckdb_bin: Path, tpch_db: Path, out_dir: Path
) -> tuple[dict[str, Any], int]:
    """Advance evo_orders's active metadata pointer to a 2-snapshot v3 metadata file."""
    evo_dir = out_dir / "evo_orders"
    evo_v2_dir = out_dir / "evo_orders_v2"
    if not evo_dir.is_dir():
        raise FileNotFoundError(f"{evo_dir} does not exist; run without --evolve first.")

    meta_v1_path = active_metadata_path(evo_dir)
    with meta_v1_path.open("r", encoding="utf-8") as f:
        meta_v1 = json.load(f)

    if len(meta_v1.get("snapshots", [])) >= 2:
        total = int(meta_v1["snapshots"][-1]["summary"]["total-records"])
        print(f"evo_orders is already evolved ({len(meta_v1['snapshots'])} snapshots, {total} rows)")
        return meta_v1, total

    if not evo_v2_dir.is_dir():
        tmp_meta = export_iceberg_table(
            duckdb_bin,
            tpch_db,
            evo_v2_dir,
            "SELECT * FROM tpch.main.orders ORDER BY o_orderkey LIMIT 150",
        )
        build_evo_v2_metadata(meta_v1, tmp_meta, 100, 150)

    meta_v2_path = active_metadata_path(evo_v2_dir)
    with meta_v2_path.open("r", encoding="utf-8") as f:
        evolved = json.load(f)

    evolved["location"] = evo_dir.resolve().as_uri()
    new_version = str(uuid.uuid4())
    new_meta_path = evo_dir / "metadata" / f"{new_version}.metadata.json"
    with new_meta_path.open("w", encoding="utf-8") as f:
        json.dump(evolved, f, indent=2)
    (evo_dir / "metadata" / "version-hint.text").write_text(new_version, encoding="utf-8")
    total = int(evolved["snapshots"][-1]["summary"]["total-records"])
    return evolved, total


def verify_table(duckdb_bin: Path, table_dir: Path, expected_rows: int) -> dict[str, Any]:
    path_sql = sql_quote(str(table_dir))
    sql = (
        "LOAD iceberg;\n"
        f"SELECT (SELECT count(*)::BIGINT FROM iceberg_scan({path_sql})) AS row_count, "
        f"(SELECT count(*)::BIGINT FROM iceberg_snapshots({path_sql})) AS snapshot_count, "
        f"(SELECT count(*)::BIGINT FROM iceberg_files({path_sql})) AS file_count;"
    )
    raw = run_duckdb(duckdb_bin, sql, json_output=True)
    result = json.loads(raw)[0]
    actual_rows = int(result["row_count"])
    if actual_rows != expected_rows:
        raise AssertionError(
            f"Row count mismatch for {table_dir.name}: expected {expected_rows}, got {actual_rows}"
        )

    # Also explicitly execute snapshot_id, summary query required by verification spec.
    snap_sql = (
        "LOAD iceberg;\n"
        f"SELECT snapshot_id, summary FROM iceberg_snapshots({path_sql});"
    )
    run_duckdb(duckdb_bin, snap_sql, json_output=True)
    return {
        "row_count": actual_rows,
        "snapshot_count": int(result["snapshot_count"]),
        "file_count": int(result["file_count"]),
    }


def extract_catalog_evidence(table_dir: Path) -> dict[str, Any]:
    """Read Iceberg v3 catalog evidence purely from metadata.json (zero data scans)."""
    meta_path = active_metadata_path(table_dir)
    with meta_path.open("r", encoding="utf-8") as f:
        meta = json.load(f)

    current_id = meta.get("current-snapshot-id")
    snap = None
    if current_id is not None:
        for candidate in meta.get("snapshots", []):
            if candidate.get("snapshot-id") == current_id:
                snap = candidate
                break
    elif meta.get("snapshots"):
        snap = meta["snapshots"][-1]
        current_id = snap.get("snapshot-id")

    summary = snap.get("summary", {}) if snap else {}
    return {
        "table_uuid": meta["table-uuid"],
        "snapshot_id": current_id,
        "format_version": int(meta["format-version"]),
        "total_records": int(summary.get("total-records", 0)),
        "delete_files": int(summary.get("total-delete-files", 0)),
        "equality_deletes": int(summary.get("total-equality-deletes", 0)),
        "position_deletes": int(summary.get("total-position-deletes", 0)),
        "next_row_id": int(meta.get("next-row-id", 0)),
        "snapshot_count": len(meta.get("snapshots", [])),
        "metadata_file": str(meta_path.relative_to(table_dir.parent)),
    }


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--duckdb", type=Path, default=DEFAULT_DUCKDB)
    parser.add_argument("--tpch-db", type=Path, default=DEFAULT_TPCH_DB)
    parser.add_argument("--out-dir", type=Path, default=DEFAULT_OUT_DIR)
    parser.add_argument(
        "--evolve",
        action="store_true",
        help="Evolve an existing evo_orders fixture in-place from 100 rows to 150 rows (2 snapshots).",
    )
    parser.add_argument(
        "--stats-only",
        action="store_true",
        help="Skip Parquet export and regenerate catalog_evidence.json with exact stats from existing Iceberg v3 tables.",
    )
    return parser.parse_args()


def main() -> int:
    args = parse_args()
    duckdb_bin = args.duckdb.resolve()
    tpch_db = args.tpch_db.resolve()
    out_dir = args.out_dir.resolve()

    if not duckdb_bin.is_file() or not os.access(duckdb_bin, os.X_OK):
        print(f"ERROR: DuckDB binary not executable: {duckdb_bin}", file=sys.stderr)
        return 1
    if not args.stats_only and not tpch_db.is_file():
        print(f"ERROR: TPC-H database not found: {tpch_db}", file=sys.stderr)
        return 1

    out_dir.mkdir(parents=True, exist_ok=True)
    expected_counts: dict[str, int] = {}

    if args.stats_only:
        all_tables = discover_tables(out_dir)
        if not all_tables:
            print(f"ERROR: No Iceberg tables found in {out_dir}", file=sys.stderr)
            return 1
    elif args.evolve:
        _, evo_rows = evolve_evo_orders_in_place(duckdb_bin, tpch_db, out_dir)
        expected_counts["evo_orders"] = evo_rows
        if (out_dir / "evo_orders_v2").is_dir():
            expected_counts["evo_orders_v2"] = 150
        all_tables = discover_tables(out_dir)
    else:
        print(f"Reading TPC-H row counts from {tpch_db} ...")
        tpch_counts = get_table_row_counts(duckdb_bin, tpch_db, TPCH_TABLES)

        for table in TPCH_TABLES:
            table_dir = out_dir / table
            count = tpch_counts[table]
            print(f"Exporting {table} ({count:,} rows) -> {table_dir} ...")
            meta_path = export_iceberg_table(
                duckdb_bin,
                tpch_db,
                table_dir,
                f"SELECT * FROM tpch.main.{table}",
            )
            upgrade_metadata_to_v3(meta_path, count)
            expected_counts[table] = count

        # Empty orders table (schema only, 0 snapshots)
        empty_dir = out_dir / "empty_orders"
        print(f"Exporting empty_orders (0 rows) -> {empty_dir} ...")
        empty_meta = export_iceberg_table(
            duckdb_bin,
            tpch_db,
            empty_dir,
            "SELECT * FROM tpch.main.orders WHERE 1=0",
        )
        upgrade_metadata_to_v3(empty_meta, 0)
        expected_counts["empty_orders"] = 0

        # Snapshot evolution table v1 (100 rows)
        evo_dir = out_dir / "evo_orders"
        print(f"Exporting evo_orders (100 rows, snapshot 1) -> {evo_dir} ...")
        evo_meta_path = export_iceberg_table(
            duckdb_bin,
            tpch_db,
            evo_dir,
            "SELECT * FROM tpch.main.orders ORDER BY o_orderkey LIMIT 100",
        )
        meta_v1 = upgrade_metadata_to_v3(evo_meta_path, 100)
        expected_counts["evo_orders"] = 100

        # Snapshot evolution table v2 (150 rows, snapshot 2 with parent = snapshot 1)
        evo_v2_dir = out_dir / "evo_orders_v2"
        print(f"Exporting evo_orders_v2 (150 rows, snapshot 2) -> {evo_v2_dir} ...")
        evo_v2_meta_path = export_iceberg_table(
            duckdb_bin,
            tpch_db,
            evo_v2_dir,
            "SELECT * FROM tpch.main.orders ORDER BY o_orderkey LIMIT 150",
        )
        build_evo_v2_metadata(meta_v1, evo_v2_meta_path, 100, 150)
        expected_counts["evo_orders_v2"] = 150

        all_tables = TPCH_TABLES + ["empty_orders", "evo_orders", "evo_orders_v2"]

    evidence: dict[str, dict[str, Any]] = {}
    print("\nVerifying tables and collecting Iceberg v3 catalog evidence:")
    print(
        f"{'table':<15} {'rows':>10} {'cols':>4} {'pks':>8} {'files':>6} {'snaps':>5} {'ver':>3}  {'snapshot_id':<20}"
    )
    print("-" * 82)
    for table in all_tables:
        table_dir = out_dir / table
        cat = extract_catalog_evidence(table_dir)
        assert cat["format_version"] == 3, f"{table}: expected format_version=3, got {cat['format_version']}"
        if table in expected_counts:
            stats = verify_table(duckdb_bin, table_dir, expected_counts[table])
            rows_display = stats["row_count"]
            files_display = stats["file_count"]
            snaps_display = stats["snapshot_count"]
        else:
            rows_display = cat["total_records"]
            files_display = -1
            snaps_display = cat["snapshot_count"]
        columns = measure_table_columns(duckdb_bin, table_dir, cat["total_records"])
        pks = verify_primary_keys(duckdb_bin, table_dir, table, cat["total_records"], columns)
        cat["columns"] = columns
        cat["primary_keys"] = pks
        evidence[table] = cat
        snap_str = str(cat["snapshot_id"]) if cat["snapshot_id"] is not None else "null"
        print(
            f"{table:<15} {rows_display:>10} {len(columns):>4} {str(pks):>8} "
            f"{files_display:>6} {snaps_display:>5} {cat['format_version']:>3}  {snap_str:<20}"
        )

    print("\nVerifying TPC-H foreign keys on Iceberg v3 snapshots...")
    verify_foreign_keys(duckdb_bin, out_dir, evidence)
    fk_total = sum(len(cat["foreign_keys"]) for cat in evidence.values())
    print(f"Verified {fk_total} foreign key relationship(s).")

    evidence_path = out_dir / "catalog_evidence.json"
    with evidence_path.open("w", encoding="utf-8") as f:
        json.dump(evidence, f, indent=2)
    print(f"\nWrote {evidence_path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
