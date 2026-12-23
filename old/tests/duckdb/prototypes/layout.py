"""Build date or year/order-key fact copies and certify each mixed Iceberg catalog.

Run once for each layout, using the same ROOT as the original ROOT/iceberg fixture:
    python3 tests/duckdb/prototypes/layout.py CLI ROOT ROOT/sorted
    python3 tests/duckdb/prototypes/layout.py CLI ROOT ROOT/yearly --year
Pass --scale 10 for SF10. Use --stats-only to refresh evidence for an existing copy.
"""
import argparse
import json
import os
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from layout_catalog import copy_rows, identity
from make_iceberg_v3 import TPCH_TABLES, active_metadata_path, get_table_row_counts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cli", type=Path)
    parser.add_argument("root", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--scale", type=int, default=2)
    parser.add_argument("--year", action="store_true")
    parser.add_argument("--stats-only", action="store_true")
    args = parser.parse_args()
    cli, root, output = args.cli.resolve(), args.root.resolve(), args.output.resolve()
    source = root / f"tpch-sf{args.scale}.db"
    columns = {"orders": "o_orderdate", "lineitem": "l_shipdate"}
    if not args.stats_only:
        counts = get_table_row_counts(cli, source, list(columns))
        output.mkdir(exist_ok=False)
        for table, column in columns.items():
            target = output / table
            base = root / "iceberg" / table
            original = identity(base)
            if original["total_records"] != counts[table]:
                raise ValueError(f"fixture row count differs at {base}")
            order = f"year({column}), {column[0]}_orderkey" if args.year else column
            copy_rows(cli, root, base, target, order, original)
            stamp = dict(original=original, copy=identity(target))
            (output / f"{table}.source.json").write_text(json.dumps(stamp))

    # The existing evidence builder verifies all keys against the actual snapshots.
    # Point its dimension lookups to the exact same tables used by both engines.
    for table in TPCH_TABLES:
        location = output / table
        if table not in columns:
            original = root / "iceberg" / table
            if not location.exists():
                location.symlink_to(os.path.relpath(original, output), target_is_directory=True)
            if not location.samefile(original):
                raise ValueError(f"{location} must point to {original}")
        active_metadata_path(location)
    builder = Path(__file__).resolve().parents[1] / "make_iceberg_v3.py"
    subprocess.run([sys.executable, builder, "--duckdb", cli, "--out-dir", output,
                    "--stats-only"], check=True)


if __name__ == "__main__":
    main()
