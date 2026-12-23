"""Offline SQL design checks only. No planner, cache or scheduler changes."""
import ast
import sys
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from time import perf_counter

from portfolio import bind, connect, ms, quote, verify
from portfolio_balanced import decode
from portfolio_state_probe import ranges


def parameters(q, p):
    if q == 9:
        return dict(needle=p['%green%'].strip('%'))
    if q == 3:
        return dict(segment=p['BUILDING'], cutoff=p['1995-03-15'])
    if q == 18:
        return dict(bound=int(p['> 300'].split()[-1]), k=int(p['LIMIT 100'].split()[-1]))
    if q == 16:
        return dict(brand=p['Brand#45'], prefix=p['MEDIUM POLISHED%'],
                    sizes=list(ast.literal_eval(p['49, 14, 23, 45, 19, 3, 36, 9'])))
    if q == 2:
        return dict(size=int(p['p_size = 15'].split()[-1]), material=p['%BRASS'][1:], region=p['EUROPE'])
    if q == 11:
        return dict(nation=p['GERMANY'], fraction=p['0.0001000000'])
    dates = dict(lo=p['1994-01-01'], hi=p['1995-01-01'])
    if q == 6:
        return dict(**dates, a=p['0.05'], b=p['0.07'], qty=int(p['l_quantity < 24'].split()[-1]))
    return dict(**dates, modes=list(ast.literal_eval(p["'MAIL', 'SHIP'"])))


def probe(db, pins, tmp, cases, q):
    path = Path(__file__).with_name('mv_design') / f'q{q}.sql'
    build, reader = path.read_text().split('-- reader')
    build, _, guard = build.partition('-- guard')
    dest = Path(tmp) / f'q{q}.parquet'
    start = perf_counter()
    build = build.strip().removesuffix(';')
    if q in (2, 11, 12):
        # Run each independent range on this immutable, delete-free fixture.
        names = [('lineitem','l_orderkey'), ('orders','o_orderkey')] if q == 12 else [
            ('partsupp','ps_partkey'), ('part','p_partkey')]
        files = []
        for t, key in names:
            meta = json.loads(Path(pins[t]['path']).read_text())
            assert len(meta['snapshots']) == 1 and meta['snapshots'][0]['summary']['total-delete-files'] == '0'
            files.append(ranges(db, pins[t], key))
        a,b = files
        assert [(r[1],r[2]) for r in a] == [(r[1],r[2]) for r in b]
        assert all(x[2]<y[1] for x,y in zip(a,a[1:]))
        if q == 2:
            assert db.execute("select count(*)=count(distinct s_suppkey) from supplier").fetchone()[0]
            for token in ['TIN','NICKEL','BRASS','STEEL','COPPER']:
                assert not db.execute("""select count(*) from part where ends_with(p_type,?)
                    is distinct from (regexp_extract(p_type, '[^ ]+$')=?)""",[token,token]).fetchone()[0]
        if '-- merge' in build:
            unit, build = build.split('-- merge')
        else:
            unit, build = build, 'FROM partials ORDER BY 1,2'
        for i in range(len(a)):
            for (t,_), group in zip(names,files,strict=True):
                db.execute(f'CREATE OR REPLACE VIEW {t} AS FROM read_parquet({quote(group[i][0])})')
            prefix = 'CREATE OR REPLACE TEMP TABLE partials AS ' if i == 0 else 'INSERT INTO partials '
            db.execute(prefix + unit)
        for t,_ in names:
            bind(db,t,Path(pins[t]['path']))
    n = db.execute(f'COPY ({build}) TO {quote(dest)} (FORMAT parquet, COMPRESSION zstd)').fetchone()[0]
    print(q, 'build ms', ms(start), 'rows', n, 'bytes', dest.stat().st_size, flush=True)
    db.execute(f'CREATE OR REPLACE VIEW mv AS FROM read_parquet({quote(dest)})')
    if q == 11:
        entry, ref = next((e,r) for e,r in cases if e['tag']=='Q11')
        p = entry['params'].copy()
        original = p['0.0001000000']
        p['0.0001000000'] = '0.0000025000'
        sql = ref['sql'].replace(original, p['0.0001000000'])
        check = db.execute(sql)
        cols = check.description
        rows = check.fetchall()
        assert rows and not db.execute(guard, dict(nation=p['GERMANY'], fraction='0.0000010000')).fetchone()[0]
        print('Q11 additional nonempty case first, lower threshold correctly rejected')
        cases = [(dict(tag='Q11',params=p),dict(cols=[(c[0],str(c[1])) for c in cols], rows=rows)), *cases]
    for entry, ref in cases:
        if entry['tag'] != f'Q{q}':
            continue
        params = parameters(q, entry['params'])
        start = perf_counter()
        if guard and not db.execute(guard, params).fetchone()[0]:
            raise ValueError('prefix exhausted, use original query')
        r = db.execute(reader, params)
        cols = [(c[0], str(c[1])) for c in r.description]
        rows = r.fetchall()
        elapsed = ms(start)
        verify(q, (0, [tuple(c) for c in ref['cols']], ref['rows']), (elapsed, cols, rows))
        print(q, 'verified', len(rows), 'rows, read ms', elapsed, flush=True)


def main(root, results, queries):
    catalog = json.loads((root/'catalog_evidence.json').read_text())
    trace = json.loads((results/'direct.json').read_text())['trace']
    refs = [json.loads(s, object_hook=decode) for s in (results/'reference.jsonl').read_text().splitlines()]
    cases = list(zip(trace, refs, strict=True))
    with connect() as db, TemporaryDirectory() as tmp:
        db.execute("SET memory_limit='8GB'; SET max_temp_directory_size='32GB'; SET preserve_insertion_order=false")
        pins = {t: bind(db, t, root / meta['metadata_file']) for t, meta in catalog.items()}
        for q in queries:
            probe(db, pins, tmp, cases, q)


if __name__ == '__main__':
    main(Path(sys.argv[1]).resolve(), Path(sys.argv[2]), list(map(int, sys.argv[3:])))
