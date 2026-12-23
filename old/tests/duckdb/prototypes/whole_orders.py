"""Write complete, disjoint ranges of orders to one immutable Iceberg layout.
Run via uv run --python 3.13 --with 'pyiceberg[pyarrow,sql-sqlite]==0.12.0'.
"""
import argparse
import json
from pathlib import Path
from urllib.parse import urlparse

from pyiceberg.catalog import load_catalog
from pyiceberg.schema import Schema
from layout_catalog import snapshot, identity, run_duckdb, sql_quote, upgrade_metadata_to_v3
from order_index import certify
from make_iceberg_v3 import extract_catalog_evidence


def build(cli, root, count):
    base = root / "iceberg/lineitem"
    original, _, fields = snapshot(base)
    # Reuse the existing full sorted replica for range reads only.
    src = root / "l_orderkey/lineitem"
    stamp = json.loads((src.parent / "source.json").read_text())
    if stamp["original"] != original or stamp["copy"] != identity(src):
        raise ValueError("stale source layout")
    target = root / "whole_orders/lineitem"
    target.parent.mkdir(exist_ok=False)
    (target / "data").mkdir(parents=True)
    source = f"iceberg_scan({sql_quote(str(src))},snapshot_from_id={stamp['copy']['snapshot_id']})"
    bounds = json.loads(run_duckdb(cli, f"LOAD iceberg; SELECT min(l_orderkey) lo, max(l_orderkey) hi, count(*)-count(l_orderkey) missing FROM {source}", json_output=True))[0]
    if bounds['missing'] or count < 2:
        raise ValueError("need non-null order keys and multiple ranges")
    width = (bounds['hi'] - bounds['lo'] + count) // count
    field_ids = "{" + ", ".join(f"{f['name']}: {f['id']}" for f in fields) + "}"
    for i in range(count):
        path = target / "data" / f"orders-{i:04d}.parquet"
        lo = bounds["lo"] + i * width
        run_duckdb(cli, f"""
            LOAD iceberg;
            SET threads=1;
            COPY (SELECT * FROM {source}
                  WHERE l_orderkey >= {lo} AND l_orderkey < {lo + width}
                  ORDER BY l_orderkey, l_linenumber)
            TO {sql_quote(str(path))} (FORMAT PARQUET, FIELD_IDS {field_ids}, COMPRESSION zstd, ROW_GROUP_SIZE 131072);
        """)
        print(path.name, flush=True)
    if identity(src) != stamp['copy'] or identity(base) != original:
        raise ValueError("source changed during write")
    publish(cli, root, target, fields, original)


def publish(cli, root, target, fields, original):
    publish_files(target, fields, original)
    validate(cli, root, target, original)


def publish_files(target, fields, original):
    catalog = load_catalog("fixture", type="in-memory", warehouse=target.parent.as_uri())
    catalog.create_namespace("fixture")
    table = catalog.create_table("fixture." + target.name, location=target.as_uri(),
                                 schema=Schema.model_validate({"type":"struct","fields":fields,"schema-id":0}),
                                 properties={"format-version":"2"})
    table.add_files([p.as_uri() for p in sorted((target / "data").glob("*.parquet"))])
    name = Path(urlparse(table.metadata_location).path).name
    (target / "metadata/version-hint.text").write_text(name.removesuffix(".metadata.json"))
    upgrade_metadata_to_v3(target / "metadata" / name, original["total_records"])


def validate(cli, root, target, original):
    evidence = certify(cli, target)
    if evidence['shared_order_keys'] or evidence['source']['total_records'] != original['total_records']:
        raise ValueError("overlap or coverage error")
    evidence['original'] = original
    if identity(root / 'iceberg/lineitem') != original:
        raise ValueError("base snapshot changed")
    (target.parent / 'certificate.json').write_text(json.dumps(evidence, indent=2)+'\n')

    register(root, evidence)


def register(root, evidence):
    dest = root / "whole_orders"
    source = root / "iceberg"
    table = dest / "lineitem"
    for path in source.iterdir():
        if path.is_dir() and path.name != "lineitem":
            (dest / path.name).symlink_to(path, target_is_directory=True)
    catalog = json.loads((source / "catalog_evidence.json").read_text())
    # All columns and constraints survive the full-row permutation.
    if any(catalog["lineitem"][k] != v for k, v in evidence["original"].items()):
        raise ValueError("stale statistics")
    catalog["lineitem"].update(extract_catalog_evidence(table))
    (dest / "catalog_evidence.json").write_text(json.dumps(catalog, indent=2))
    stamp, hint, fields = snapshot(table)
    if stamp != evidence["source"] or evidence["shared_order_keys"]:
        raise ValueError("invalid certificate")
    key = fields.index(evidence["keys"][0])
    with (dest / "ranges.tsv").open("w") as out:
        print(stamp["table_uuid"], stamp["snapshot_id"], hint, key, len(evidence["files"]), file=out)
        for f in evidence["files"]:
            print(Path(urlparse(f["path"]).path).name, f["lo"][0], f["hi"][0], f["n"], file=out)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cli", type=Path)
    parser.add_argument("root", type=Path)
    parser.add_argument("--files", type=int, default=12)
    args = parser.parse_args()
    build(args.cli.resolve(), args.root.resolve(), args.files)
