"""Verify file ordering in an immutable Iceberg snapshot."""
import json

from layout_catalog import identity, run_duckdb, snapshot, sql_quote


def certify(cli, table):
    source, _, fields = snapshot(table)
    paths = json.loads(run_duckdb(cli, f"""
        LOAD iceberg;
        SELECT file_path FROM iceberg_metadata({sql_quote(str(table))})
        WHERE content='DATA' AND status='ADDED'
    """, json_output=True))
    files = []
    for item in paths:
        path = item['file_path']
        # Validate consecutive physical row numbers as well as both sort keys.
        # Reject any file whose read order cannot be established.
        stats = json.loads(run_duckdb(cli, f"""
            SET threads=1;
            SET preserve_insertion_order=true;
            WITH stream AS (
                SELECT file_row_number AS pos, l_orderkey AS k, l_linenumber AS ln,
                       lag(file_row_number) OVER () AS prev_pos,
                       lag(l_orderkey) OVER () AS prev_k,
                       lag(l_linenumber) OVER () AS prev_ln
                FROM read_parquet({sql_quote(path)}, file_row_number=true)
            )
            SELECT count(*) AS n,
                   count(*) FILTER (WHERE k IS NULL OR ln IS NULL OR
                       pos <> coalesce(prev_pos + 1, 0) OR k < prev_k OR
                       (k = prev_k AND ln <= prev_ln)) AS violations,
                   [arg_min(k,pos),arg_min(ln,pos)] AS lo,
                   [arg_max(k,pos),arg_max(ln,pos)] AS hi
            FROM stream
        """, json_output=True))[0]
        if not stats['n'] or stats['violations']:
            raise ValueError(f"unverified order in {path}")
        files.append(dict(path=path, **stats))
    files.sort(key=lambda f: f['lo'])
    if sum(f['n'] for f in files) != source['total_records'] or source != identity(table):
        raise ValueError("snapshot or coverage changed")
    shared = []
    for a, b in zip(files, files[1:]):
        if a['hi'] >= b['lo']:
            raise ValueError("overlapping composite keys")
        if a['hi'][0] == b['lo'][0]:
            shared.append(a['hi'][0])
    by_name = {f['name']: f for f in fields}
    return dict(source=source, files=files, shared_order_keys=shared,
                keys=[by_name[k] for k in ('l_orderkey', 'l_linenumber')],
                direction='ascending', nulls='absent', scope='file contents only')
