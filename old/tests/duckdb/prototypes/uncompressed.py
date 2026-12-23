"""Re-encode full, immutable Iceberg fixture files with configurable Parquet row groups and compression."""
import argparse
import os
import subprocess
import json
from pathlib import Path

from layout_catalog import identity, run_duckdb, snapshot, sql_quote


def check_encoding(cli, table, codec, group_rows):
    paths = json.loads(run_duckdb(cli, f"""
        LOAD iceberg;
        SELECT file_path FROM iceberg_metadata({sql_quote(str(table))})
        WHERE content='DATA' AND status='ADDED' ORDER BY file_path
    """, json_output=True))
    files = ", ".join(sql_quote(f["file_path"]) for f in paths)
    if not files:
        raise ValueError(f"no data files at {table}")
    stats = json.loads(run_duckdb(cli, f"""
        SELECT compression, max(row_group_num_rows) AS largest
        FROM parquet_metadata([{files}]) GROUP BY compression
    """, json_output=True))
    if len(stats) != 1 or stats[0]["compression"] != codec.upper() or stats[0]["largest"] > group_rows:
        raise ValueError(f"unexpected encoding at {table}: {stats}")


def rewrite(cli, src, dest, codec="uncompressed", group_rows=131072):
    if codec not in ("snappy", "uncompressed") or group_rows <= 0 or group_rows % 2048:
        raise ValueError("expected snappy or uncompressed and a positive multiple of 2048 rows")
    original, _, fields = snapshot(src)
    paths = json.loads(run_duckdb(cli, f"""
        LOAD iceberg;
        SELECT file_path FROM iceberg_metadata({sql_quote(str(src))})
        WHERE content='DATA' AND status='ADDED' ORDER BY file_path
    """, json_output=True))
    data = dest / "data"
    data.mkdir(parents=True)
    ids = "{" + ", ".join(f"{f['name']}: {f['id']}" for f in fields) + "}"
    for i, f in enumerate(paths):
        path = data / f"file-{i:05d}.parquet"
        run_duckdb(cli, f"""
            SET threads=1;
            SET preserve_insertion_order=true;
            COPY (SELECT * FROM read_parquet({sql_quote(f['file_path'])}))
            TO {sql_quote(str(path))} (FORMAT PARQUET, FIELD_IDS {ids},
                COMPRESSION {codec}, ROW_GROUP_SIZE {group_rows})
        """)
    if identity(src) != original:
        raise ValueError(f"changed snapshot at {src}")
    (dest / "schema.json").write_text(json.dumps({"type":"struct", "schema-id":0, "fields":fields}))
    subprocess.run(["java", f"-Dfixture.codec={codec}", "-cp", os.environ["ICEBERG_CLASSPATH"],
                    str(Path(__file__).with_name("PublishV3.java")), str(dest)], check=True)
    stamp = identity(dest)
    if stamp["total_records"] != original["total_records"]:
        raise ValueError(f"incomplete copy at {dest}")
    check_encoding(cli, dest, codec, group_rows)
    (dest / "source.json").write_text(json.dumps(dict(original=original, copy=stamp)))
    print(dest, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cli", type=Path)
    parser.add_argument("source", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--codec", choices=("snappy", "uncompressed"), default="uncompressed")
    parser.add_argument("--group-rows", type=int, default=131072)
    args = parser.parse_args()
    rewrite(args.cli.resolve(), args.source.resolve(), args.output.resolve(), args.codec, args.group_rows)
