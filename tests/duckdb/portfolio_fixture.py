"""Tiny, local Iceberg v3 snapshot history for portfolio tests.

Requires duckdb==2.0.1 with iceberg, fastavro and pyroaring.
"""
import json
from pathlib import Path
import struct
import zlib

import duckdb
import fastavro
from pyroaring import BitMap

STAGES = ("initial", "append", "replacement", "dv1", "dv2", "compact", "empty", "rollback")


def _dv(path, target, position):
    # https://iceberg.apache.org/puffin-spec/#deletion-vector-v1
    payload = bytes.fromhex("D1D33964") + struct.pack("<QI", 1, 0) + BitMap([position]).serialize()
    blob = struct.pack(">I", len(payload)) + payload + struct.pack(">I", zlib.crc32(payload))
    footer = json.dumps({"blobs": [{
        "type": "deletion-vector-v1", "fields": [], "snapshot-id": -1, "sequence-number": -1,
        "offset": 4, "length": len(blob),
        "properties": {"referenced-data-file": target, "cardinality": "1"},
    }]}).encode()
    path.write_bytes(b"PFA1" + blob + b"PFA1" + footer + struct.pack("<II", len(footer), 0) + b"PFA1")
    return dict(file_path=path.as_uri(), file_format="PUFFIN", partition={}, record_count=1,
                file_size_in_bytes=path.stat().st_size, content=1, referenced_data_file=target,
                content_offset=4, content_size_in_bytes=len(blob))


def _optional(name, field_id):
    return {"name": name, "field-id": field_id, "type": ["null", "long"], "default": None}


def make(root: Path) -> list[Path]:
    """Create a fresh lineitem table and return metadata pins in STAGES order."""
    root = root.resolve()
    root.mkdir(parents=True, exist_ok=True)
    with duckdb.connect() as con:
        con.execute("load iceberg")
        con.execute("""create table rows_src as select
            i as l_orderkey, 1::bigint l_partkey, 2::bigint l_suppkey, 1::bigint l_linenumber,
            (case when i<>3 then i end)::decimal(15,2) l_quantity,
            (i*100)::decimal(15,2) l_extendedprice, 0.06::decimal(15,2) l_discount,
            0.02::decimal(15,2) l_tax, 'N' l_returnflag, 'O' l_linestatus,
            date '1994-02-01' l_shipdate, date '1994-02-02' l_commitdate,
            date '1994-02-03' l_receiptdate, 'DELIVER IN PERSON' l_shipinstruct,
            'AIR' l_shipmode, NULL::varchar l_comment from range(1,7) t(i)""")
        # Use the native writer for Parquet field IDs, statistics and base Avro schemas.
        data = {}
        for name, keys in dict(a="1,2,3", b="4,5", c="6").items():
            loc = root / name
            con.execute(f"copy (select * from rows_src where l_orderkey in ({keys}) order by 1) "
                        "to ? (format iceberg)", [str(loc)])
            meta = json.loads(next((loc / "metadata").glob("*.metadata.json")).read_text())
            for avro in (loc / "metadata").glob("*.avro"):
                with avro.open("rb") as src:
                    reader = fastavro.reader(src)
                    if reader.writer_schema["name"] == "manifest_entry":
                        entry_schema = reader.writer_schema
                        attrs = {k: v for k, v in reader.metadata.items() if not k.startswith("avro.")}
                        data[name] = next(reader)["data_file"]
                    else:
                        list_schema = reader.writer_schema
        # Compaction preserves the row IDs and update sequences inherited from
        # a (IDs 0,2) and c (ID 5). The two lineage columns stay hidden.
        compact = root / "compact.parquet"
        ids = {f["name"]: f["id"] for f in meta["schemas"][0]["fields"]}
        ids.update(_row_id=2147483540, _last_updated_sequence_number=2147483539)
        con.execute(f"""copy (select *, l_orderkey - 1 as _row_id,
            (case when l_orderkey=6 then 3 else 1 end)::bigint as _last_updated_sequence_number
            from rows_src where l_orderkey in (1,3,6) order by 1)
            to ? (format parquet, field_ids {ids})""", [str(compact)])
        data["d"] = dict(file_path=compact.as_uri(), file_format="PARQUET", partition={},
                         record_count=3, file_size_in_bytes=compact.stat().st_size, content=0)
        fields = next(f for f in entry_schema["fields"] if f["name"] == "data_file")["type"]["fields"]
        fields.extend([_optional("first_row_id", 142), _optional("content_offset", 144),
                       _optional("content_size_in_bytes", 145)])
        list_schema["fields"].append(_optional("first_row_id", 520))
        attrs["format-version"] = "3"
        for pos in (0, 1):
            name = f"dv{pos+1}"
            data[name] = _dv(root / (name + ".puffin"), data["a"]["file_path"], pos)
        meta.update({"location": root.as_uri(), "format-version": 3, "next-row-id": 0,
                     "snapshots": [], "snapshot-log": []})
        pins = []
        manifests = {}
        live = set()
        history = [
            ("append", ["a"], [1,2,3]),
            ("append", ["a","b"], [1,2,3,4,5]),
            ("overwrite", ["a","c"], [1,2,3,6]),
            ("delete", ["a","c","dv1"], [2,3,6]),
            ("overwrite", ["a","c","dv2"], [1,3,6]),
            ("replace", ["d"], [1,3,6]),
            ("delete", [], []),
            ("rollback", ["a","b"], [1,2,3,4,5]),
        ]
        for seq, (op, names, expected) in enumerate(history, 1):
            now = meta["last-updated-ms"] + 1
            sid = 2 if op == "rollback" else seq
            if op != "rollback":
                first = meta["next-row-id"]
                records = []
                for name in names + sorted(live.difference(names)):
                    if name in names and name in live:
                        records.append(manifests[name])
                        continue
                    removed = name not in names
                    item = data[name]
                    size, content = item["record_count"], item["content"]
                    if not removed and not content:
                        item["first_row_id"] = meta["next-row-id"]
                        meta["next-row-id"] += size
                    origin = manifests[name]["sequence_number"] if removed else seq
                    entry = dict(status=2 if removed else 1, snapshot_id=sid,
                                 sequence_number=origin, file_sequence_number=origin, data_file=item)
                    path = root / f"{seq}-{name}.avro"
                    with path.open("wb") as dest:
                        fastavro.writer(dest, entry_schema, [entry], metadata={
                            **attrs, "content": "deletes" if content else "data"})
                    manifest = dict(manifest_path=path.as_uri(), manifest_length=path.stat().st_size,
                                    partition_spec_id=0, added_snapshot_id=sid,
                                    added_files_count=int(not removed), added_rows_count=0 if removed else size,
                                    existing_files_count=0, existing_rows_count=0,
                                    deleted_files_count=int(removed), deleted_rows_count=size if removed else 0,
                                    content=content, sequence_number=seq, min_sequence_number=origin,
                                    first_row_id=None if removed else item.get("first_row_id"))
                    records.append(manifest)
                    manifests[name] = manifest
                live = set(names)
                listing = root / f"snap-{sid}.avro"
                with listing.open("wb") as dest:
                    fastavro.writer(dest, list_schema, records, metadata={
                        "format-version": "3", "snapshot-id": str(sid), "sequence-number": str(seq),
                        "parent-snapshot-id": str(sid-1) if sid > 1 else "null"})
                deletes = sum(data[n]["content"] for n in names)
                snap = {"snapshot-id": sid, "timestamp-ms": now, "sequence-number": seq,
                        "manifest-list": listing.as_uri(), "schema-id": 0,
                        "first-row-id": first, "added-rows": meta["next-row-id"] - first,
                        "summary": {"operation": op, "total-records": str(len(expected)+deletes),
                                    "total-data-files": str(len(names)-deletes),
                                    "total-delete-files": str(deletes), "total-equality-deletes": "0",
                                    "total-position-deletes": str(deletes)}}
                if sid > 1:
                    snap["parent-snapshot-id"] = sid - 1
                meta["snapshots"].append(snap)
                meta["last-sequence-number"] = seq
            meta.update({"current-snapshot-id": sid, "last-updated-ms": now,
                         "refs": {"main": {"type": "branch", "snapshot-id": sid}}})
            meta["snapshot-log"].append({"snapshot-id": sid, "timestamp-ms": now})
            pin = root / f"{seq}-{STAGES[seq-1]}.metadata.json"
            pin.write_text(json.dumps(meta))
            actual = con.execute("select l_orderkey, filename from iceberg_scan(?, filename=true) "
                                 "order by 1", [str(pin)]).fetchall()
            files = {data[n]["file_path"] for n in names if data[n]["content"] == 0}
            if [k for k, _ in actual] != expected or {f for _, f in actual} != files:
                raise AssertionError((pin, expected, actual))
            pins.append(pin)
        return pins


if __name__ == "__main__":
    import tempfile
    with tempfile.TemporaryDirectory() as tmp:
        print(make(Path(tmp)))
