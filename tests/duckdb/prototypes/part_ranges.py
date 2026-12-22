"""Build immutable full-row replicas partitioned on shared part-key ranges."""
import argparse
import json
from pathlib import Path

from whole_orders import (snapshot, identity, run_duckdb, sql_quote, publish_files,
                          extract_catalog_evidence)

TABLES = {
    "lineitem": ("l_partkey", "l_suppkey"),
    "partsupp": ("ps_partkey", "ps_suppkey"),
    "part": ("p_partkey",),
}


def build(cli, root, count, codec):
    base = root / "iceberg"
    dest = root / ("part_ranges" if codec == "zstd" else "part_ranges_" + codec)
    catalog = json.loads((base / "catalog_evidence.json").read_text())
    dest.mkdir()
    bounds = json.loads(run_duckdb(cli, f"""
        LOAD iceberg;
        SELECT min(p_partkey) lo, max(p_partkey) hi
        FROM iceberg_scan({sql_quote(str(base / 'part'))})
    """, json_output=True))[0]
    width = (bounds['hi'] - bounds['lo'] + count) // count
    for name, keys in TABLES.items():
        target = dest / name
        (target / "data").mkdir(parents=True)
        original, _, fields = snapshot(base / name)
        if any(catalog[name][k] != v for k, v in original.items()):
            raise ValueError("stale statistics")
        src = base / name
        if name != "part":
            src = root / keys[0] / name
            stamp = json.loads((src.parent / "source.json").read_text())
            if stamp["original"] != original or stamp["copy"] != identity(src):
                raise ValueError("stale sorted input")
        source = identity(src)
        ids = "{" + ", ".join(f"{f['name']}: {f['id']}" for f in fields) + "}"
        for i in range(count):
            path = target / "data" / f"range-{i:04d}.parquet"
            lo = bounds["lo"] + i * width
            run_duckdb(cli, f"""
                LOAD iceberg;
                SET threads=1;
                COPY (SELECT * FROM iceberg_scan({sql_quote(str(src))},snapshot_from_id={source['snapshot_id']})
                      WHERE {keys[0]} >= {lo} AND {keys[0]} < {lo + width}
                      ORDER BY {', '.join(keys)})
                TO {sql_quote(str(path))} (FORMAT PARQUET, FIELD_IDS {ids}, COMPRESSION {codec}, ROW_GROUP_SIZE 131072);
            """)
            print(name, i, flush=True)
        if source != identity(src) or original != identity(base / name):
            raise ValueError("source changed")
        publish_files(target, fields, original)
        catalog[name].update(extract_catalog_evidence(target))
    for path in base.iterdir():
        if path.is_dir() and path.name not in TABLES:
            (dest / path.name).symlink_to(path, target_is_directory=True)
    (dest / "catalog_evidence.json").write_text(json.dumps(catalog, indent=2))


def certify(cli, root, count, codec):
    dest = root / ("part_ranges" if codec == "zstd" else "part_ranges_" + codec)
    records = []
    files = []
    for name, keys in TABLES.items():
        target = dest / name
        stamp, hint, fields = snapshot(target)
        paths = json.loads(run_duckdb(cli, f"""
            LOAD iceberg;
            SELECT file_path FROM iceberg_metadata({sql_quote(str(target))})
            WHERE content='DATA' AND status='ADDED' ORDER BY file_path
        """, json_output=True))
        if len(paths) != count:
            raise ValueError("missing range")
        records.append([name, stamp['table_uuid'], stamp['snapshot_id'], hint, count])
        spans = []
        total = 0
        for i, item in enumerate(paths):
            path = target / "data" / f"range-{i:04d}.parquet"
            if item["file_path"] not in (path.as_uri(), "file:" + str(path)):
                raise ValueError("manifest mismatch")
            key = keys[0]
            sub = keys[1] if len(keys) == 2 else '0'
            # Only the many side may repeat a composite key.
            cmp = '<' if name == 'lineitem' else '<='
            result = json.loads(run_duckdb(cli, f"""
                SET threads=1;
                SET preserve_insertion_order=true;
                WITH src AS (
                    SELECT file_row_number pos, {key} k, {sub} s
                    FROM read_parquet({sql_quote(str(path))}, file_row_number=true)
                ), seq AS (
                    SELECT *, lag(pos) OVER () pp, lag(k) OVER () pk, lag(s) OVER () ps FROM src
                )
                SELECT min(k) lo, max(k) hi, count(*) n, countif(k IS NULL OR s IS NULL OR
                    pos<>coalesce(pp+1,0) OR k<pk OR (k=pk AND s{cmp}ps)) errors FROM seq
            """, json_output=True))[0]
            if not result['n'] or int(result['errors']):
                raise ValueError(f"invalid sequence in {path} {result}")
            spans.append((result['lo'], result['hi']))
            total += result['n']
            records.append([path.name, *spans[-1], result['n']])
        if total != stamp['total_records'] or identity(target) != stamp:
            raise ValueError("incomplete or changed snapshot")
        files.append(spans)
    for i in range(1, count):
        if max(f[i-1][1] for f in files) >= min(f[i][0] for f in files):
            raise ValueError("overlapping partitions")
    with (dest / "ranges.tsv").open("w") as out:
        for row in records:
            print(*row, file=out)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cli", type=Path)
    parser.add_argument("root", type=Path)
    parser.add_argument("--files", type=int, default=12)
    parser.add_argument("--codec", choices=("zstd", "uncompressed", "snappy"), default="uncompressed")
    args = parser.parse_args()
    if args.files < 2:
        parser.error("at least two ranges are required")
    build(args.cli.resolve(), args.root.resolve(), args.files, args.codec)
    certify(args.cli.resolve(), args.root.resolve(), args.files, args.codec)
