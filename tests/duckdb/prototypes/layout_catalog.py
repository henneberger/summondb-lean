"""Build full-row Iceberg copies ordered for scans and joins, one at a time.

Run layout_catalog.py CLI ROOT after creating ROOT/iceberg, ROOT/sorted and
ROOT/yearly from a single TPC-H database. Use --catalog-only to refresh the
sidecar from existing completed copies without starting new exports.

ROOT/layouts.tsv has one line per candidate. The first candidate for each
table is its original Iceberg layout. The tab-separated fields are
table, layout directory, UUID, snapshot ID, version hint, row count,
column count, row-group count, then one record per row group. Each record
contains its row count followed by a triple per column in physical order
(compressed bytes, min code, max code). Only exact bounds are encoded.
Zero means unknown. Integer and epoch-day codes use 1 + zigzag(value).
String codes use 1 + the big-endian value of the first seven UTF-8 bytes,
padded on the right with zeros. A shared prefix cannot establish equality.
"""
import argparse
import json
import shutil
import sys
from datetime import date
from itertools import groupby
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from make_iceberg_v3 import (TPCH_TABLES, active_metadata_path, extract_catalog_evidence,
                             run_duckdb, sql_quote, upgrade_metadata_to_v3)

ORDERS = {
    "lineitem": ["l_receiptdate, l_orderkey", "l_partkey, l_suppkey", "l_suppkey, l_orderkey",
                 "l_orderkey, l_linenumber", "l_shipmode, l_shipdate"],
    "orders": ["o_custkey, o_orderdate", "o_orderstatus, o_orderdate"],
    "part": ["p_brand, p_container, p_size", "p_size, p_type, p_partkey"],
    "partsupp": ["ps_suppkey, ps_partkey", "ps_partkey, ps_supplycost"],
    "customer": ["c_nationkey, c_custkey", "c_mktsegment, c_custkey"],
    "supplier": ["s_nationkey, s_suppkey", "s_acctbal, s_nationkey"],
}


def identity(path):
    cat = extract_catalog_evidence(path)
    if cat["format_version"] != 3 or cat["snapshot_count"] != 1 or cat["delete_files"]:
        raise ValueError(f"expected a single, delete-free v3 snapshot at {path}")
    return {key: cat[key] for key in ("table_uuid", "snapshot_id", "total_records")}


def copy_rows(cli, root, source, target, order, original):
    # Reserve 15 GiB independently of the spill allowance and the
    # estimated output size (two compressed inputs plus 128 MiB).
    source_bytes = sum(f.stat().st_size for f in (source / "data").glob("*.parquet"))
    if shutil.disk_usage(root).free < (15 + 8) * 2**30 + 2 * source_bytes + 128 * 2**20:
        raise RuntimeError("insufficient disk headroom for copy and temporary sort")
    print(f"Building {target} sorted by {order}", flush=True)
    target.parent.mkdir(exist_ok=True)
    run_duckdb(cli, f"""
        SET threads=1;
        SET memory_limit='5GB';
        SET max_temp_directory_size='8GB';
        LOAD iceberg;
        COPY (SELECT * FROM iceberg_scan({sql_quote(str(source))}) ORDER BY {order})
        TO {sql_quote(str(target))} (FORMAT ICEBERG);
    """)
    if original != identity(source):
        raise ValueError(f"source changed while copying {source}")
    upgrade_metadata_to_v3(active_metadata_path(target), original["total_records"])


def build(cli, root):
    for table, orders in ORDERS.items():
        source = root / "iceberg" / table
        for order in orders:
            label = order.split(",")[0]
            target = root / label / table
            stamp = target.parent / "source.json"
            original = identity(source)
            if target.exists():
                if json.loads(stamp.read_text()) != dict(original=original, copy=identity(target), order=order):
                    raise ValueError(f"stale copy at {target}")
                continue
            copy_rows(cli, root, source, target, order, original)
            stamp.write_text(json.dumps(dict(original=original, copy=identity(target), order=order)))


def code(kind, raw, exact):
    if raw is None or not exact:
        return 0
    if kind == "date":
        value = (date.fromisoformat(raw) - date(1970, 1, 1)).days
    elif kind == "string":
        return 1 + int.from_bytes(raw.encode("utf-8")[:7].ljust(7, b"\0"), "big")
    elif kind in ("int", "long"):
        value = int(raw)
    else:
        return 0
    return 1 + (2 * value if value >= 0 else -2 * value - 1)


def snapshot(path):
    metadata = active_metadata_path(path)
    hint = (path / "metadata/version-hint.text").read_text().strip()
    if metadata.name != hint + ".metadata.json":
        raise ValueError(f"metadata hint mismatch at {path}")
    meta = json.loads(metadata.read_text())
    return identity(path), hint, meta["schemas"][0]["fields"]


def layout_row(cli, path, base_fields):
    cat, hint, fields = snapshot(path)
    if fields != base_fields:
        raise ValueError(f"schema differs at {path}")
    files = json.loads(run_duckdb(cli, f"""
        LOAD iceberg;
        SELECT file_path FROM iceberg_metadata({sql_quote(str(path))})
        WHERE content = 'DATA' AND status = 'ADDED' ORDER BY file_path
    """, json_output=True))
    paths = ", ".join(sql_quote(row["file_path"]) for row in files)
    columns = json.loads(run_duckdb(cli, f"""
        SELECT file_name, row_group_id, row_group_num_rows, path_in_schema, column_id,
               total_compressed_size, stats_min_value, stats_max_value, min_is_exact, max_is_exact
        FROM parquet_metadata([{paths}]) ORDER BY file_name, row_group_id, column_id
    """, json_output=True))
    count, width = 0, len(fields)
    row = [path.name, path.parent.name, cat["table_uuid"], cat["snapshot_id"], hint,
           cat["total_records"], width, len(columns) // width]
    for _, group in groupby(columns, key=lambda c: (c["file_name"], c["row_group_id"])):
        chunks = list(group)
        if len(chunks) != width:
            raise ValueError(f"incomplete row group at {path}")
        count += chunks[0]["row_group_num_rows"]
        row.append(chunks[0]["row_group_num_rows"])
        for i, (field, chunk) in enumerate(zip(fields, chunks)):
            if chunk["column_id"] != i or field["name"] != chunk["path_in_schema"]:
                raise ValueError(f"physical schema mismatch at {path}")
            row.extend([chunk["total_compressed_size"],
                        code(field["type"], chunk["stats_min_value"], chunk["min_is_exact"]),
                        code(field["type"], chunk["stats_max_value"], chunk["max_is_exact"])])
    if count != cat["total_records"] or snapshot(path) != (cat, hint, fields):
        raise ValueError(f"stale or incomplete copy at {path}")
    return "\t".join(map(str, row))


def catalog(cli, root, row_group_layouts=()):
    for label in row_group_layouts:
        if not label.startswith("rg") or not label[2:].isascii() or not label[2:].isdigit():
            raise ValueError("expected a row-group directory such as rg131072")
    rows = []
    evidence_by_layout = {label: json.loads((root / label / "catalog_evidence.json").read_text())
                          for label in ("iceberg", "sorted", "yearly")}
    for table in TPCH_TABLES:
        source = root / "iceberg" / table
        original, _, fields = snapshot(source)
        evidence = evidence_by_layout["iceberg"][table]
        if any(evidence[k] != v for k, v in original.items()):
            raise ValueError(f"stale source at {source}")
        rows.append(layout_row(cli, source, fields))
        if table in ("orders", "lineitem"):
            for label in ("sorted", "yearly"):
                target = root / label / table
                # Both initial layouts were generated from the same fixture.
                # Check that all measured properties and source identities still match.
                saved = evidence_by_layout[label][table]
                if any(saved[k] != v for k, v in identity(target).items()) or any(
                    saved[k] != evidence[k] for k in ("columns", "total_records", "primary_keys", "foreign_keys")
                ):
                    raise ValueError(f"stale initial layout at {target}")
                stamp = target.parent / f"{table}.source.json"
                pair = dict(original=original, copy=identity(target))
                if not stamp.exists() or json.loads(stamp.read_text()) != pair:
                    raise ValueError(f"missing or stale source stamp at {target}")
                rows.append(layout_row(cli, target, fields))
                if label == "sorted" and table == "lineitem":
                    # The writer certifies a rewrite of this exact sorted snapshot.
                    # Never infer common provenance from counts or matching bounds.
                    for name in dict.fromkeys(row_group_layouts):
                        copy = root / name / table
                        chain = json.loads((copy / "source.json").read_text())
                        if chain != dict(original=pair["copy"], copy=identity(copy)):
                            raise ValueError(f"stale row-group layout at {copy}")
                        rows.append(layout_row(cli, copy, fields))
        for order in ORDERS.get(table, []):
            target = root / order.split(",")[0] / table
            stamp = target.parent / "source.json"
            if stamp.exists():
                if json.loads(stamp.read_text()) != dict(original=original, copy=identity(target), order=order):
                    raise ValueError(f"stale copy at {target}")
                rows.append(layout_row(cli, target, fields))
    tmp = root / "layouts.tsv.tmp"
    tmp.write_text("\n".join(rows) + "\n")
    tmp.replace(root / "layouts.tsv")
    print(f"Published {len(rows)} entries at {root}/layouts.tsv", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cli", type=Path)
    parser.add_argument("root", type=Path)
    parser.add_argument("--catalog-only", action="store_true")
    parser.add_argument("--row-group-layout", action="append", default=[], metavar="rgN",
                        help="Include a re-encoded sorted/lineitem copy, repeat for multiple sizes")
    args = parser.parse_args()
    cli, root = args.cli.resolve(), args.root.resolve()
    if not args.catalog_only:
        build(cli, root)
    catalog(cli, root, args.row_group_layout)
