"""Check SQL designs outside the five-query trace against fresh DuckDB references."""
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import sys

from portfolio import TABLES, bind, connect, run, workload
from portfolio_balanced import cases
from portfolio_mv_design import probe


def main(root, queries):
    catalog = json.loads((root/'catalog_evidence.json').read_text())
    with connect() as db, TemporaryDirectory() as tmp:
        db.execute("SET memory_limit='8GB'; SET max_temp_directory_size='32GB'; SET preserve_insertion_order=false")
        pins = {t: bind(db, t, root / catalog[t]['metadata_file']) for t in TABLES}
        templates = workload(db)
        for q in queries:
            if q == 3:
                assert db.execute("""select min(o_orderdate)>=date '1970-01-01'
                    and max(l_shipdate-o_orderdate)<256 from orders
                    join lineitem on o_orderkey=l_orderkey""").fetchone()[0]
            if q == 18:
                assert db.execute("""select count(*)=count(distinct o_orderkey)
                    and count(*)=count(c_custkey) from orders
                    left join customer on o_custkey=c_custkey""").fetchone()[0]
            if q == 9:
                tokens = {r[0] for r in db.execute(
                    "select distinct unnest(string_split(p_name,' ')) from part").fetchall()}
            refs = []
            for _, i, _, p, sql in cases(templates, 4, 20261221):
                if i != q:
                    continue
                if q == 9:
                    needle = p['%green%'][1:-1]
                    assert needle in tokens and not set(needle).intersection('%_ ')
                if q == 18:
                    assert int(p['LIMIT 100'].split()[-1]) <= 150
                _, cols, rows = run(db, sql)
                refs.append((dict(tag=f'Q{q}', params=p), dict(cols=cols, rows=rows)))
            probe(db, pins, tmp, refs, q)


if __name__ == '__main__':
    main(Path(sys.argv[1]).resolve(), list(map(int, sys.argv[2:])))
