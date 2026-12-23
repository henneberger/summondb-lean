"""Execution adapter for the Lean Iceberg portfolio benchmark. DuckDB 2.0.1."""
import argparse
from hashlib import sha256
import json
import math
from pathlib import Path
import resource
import subprocess
import sys
import tempfile
from time import perf_counter
from uuid import uuid4

import duckdb

ROOT = Path(__file__).resolve().parents[2]
TABLES = 'region nation supplier customer orders part partsupp lineitem'.split()


def quote(s):
    return "'" + str(s).replace("'", "''") + "'"


def encoded(x):
    return json.dumps(x, sort_keys=True, separators=(',', ':'))


def ms(start):
    return round(1000 * (perf_counter() - start), 3)


def connect():
    if duckdb.__version__ != '2.0.1':
        raise RuntimeError("requires DuckDB 2.0.1")
    db = duckdb.connect(config={'threads': 4, 'memory_limit': '4GB',
                                'max_temp_directory_size': '1GB'})
    db.execute("load tpch; load iceberg")
    return db


def order_bounds(meta, name, data, metrics):
    """Expose signed Iceberg integer bounds for the current order-key field ID."""
    key = {'lineitem': 'l_orderkey', 'orders': 'o_orderkey'}.get(name)
    if not key:
        return []
    schema = next(s for s in meta['schemas'] if s['schema-id'] == meta['current-schema-id'])
    field = next((f for f in schema['fields'] if f['name'] == key), None)
    if not field or field['type'] not in ('long', 'int'):
        return []
    size = 8 if field['type'] == 'long' else 4
    result = []
    for _,path,_,_,count in data:
        file = metrics.get(path, {})
        bounds = [next((x['value'] for x in file.get(k) or [] if x['key'] == field['id']), b'')
                  for k in ('lower_bounds','upper_bounds')]
        if all(isinstance(v,bytes) and len(v)==size for v in bounds):
            lo,hi = (int.from_bytes(v,'little',signed=True) for v in bounds)
            if lo<=hi:
                result.append([path,[lo,[hi,count]]])
    return result


def local_metrics(db, path):
    from urllib.parse import urlsplit, unquote
    try:
        import fastavro
    except ImportError:
        return {}
    result = {}
    for uri, in db.execute("select distinct manifest_path from iceberg_metadata(?)",[str(path)]).fetchall():
        url = urlsplit(uri)
        if url.scheme not in ('file','') or url.netloc:
            continue
        with Path(unquote(url.path)).open('rb') as f:
            for record in fastavro.reader(f):
                item = record['data_file']
                if record['status'] != 2:
                    result[item['file_path']] = item
    return result


def resolve_reader(db, reader, original):
    """Run a Lean-supplied coverage check under the caller's current lease."""
    guard, sep, body = reader.partition('\n-- @guarded-reader\n')
    if not sep:
        return reader, True
    try:
        if db.execute(guard).fetchone() == (True,):
            return body, True
    except duckdb.Error:
        pass
    return original, False


def write_build(db, sql, path):
    # Lean identifies disjoint units. Bound working memory by executing
    # their UNION ALL serially and packing the small results only once.
    parts = sql.split('\nUNION ALL /* serial unit */\n')
    name = 'partial_' + uuid4().hex
    try:
        if len(parts) > 1:
            db.execute(f'CREATE TEMP TABLE {name} AS ' + parts[0])
            for unit in parts[1:]:
                db.execute(f'INSERT INTO {name} ' + unit)
            sql = 'FROM ' + name
        db.execute(f"COPY ({sql}) TO {quote(path)} (FORMAT PARQUET, COMPRESSION ZSTD)")
    finally:
        if len(parts) > 1:
            db.execute(f'DROP TABLE IF EXISTS {name}')


def bind(db, name, path, stats=(), metrics=None):
    """Only immutable, unpartitioned local v3 fixtures. Use the Iceberg reader
    for both directions. Any delete file scopes visibility to the entire pin."""
    raw = path.read_bytes()
    meta = json.loads(raw)
    if meta['format-version'] != 3 or any(p['fields'] for p in meta['partition-specs']):
        raise ValueError("unsupported Iceberg layout")
    snap = next(s for s in meta['snapshots'] if s['snapshot-id'] == meta['current-snapshot-id'])
    summary = snap['summary']
    pin = sha256(raw).hexdigest()
    items = db.execute("""select content,file_path,data_sequence_number,file_sequence_number,
        record_count from iceberg_metadata(?) where status in ('ADDED','EXISTING') order by 2""",
        [str(path)]).fetchall()
    data = [r for r in items if r[0] == 'DATA']
    if len(data) != int(summary['total-data-files']) or (
            len(items)-len(data) != int(summary['total-delete-files'])):
        raise ValueError("incomplete file inventory")
    if any(r[0] not in ('DATA', 'POSITION_DELETES') for r in items):
        raise ValueError("unsupported delete format")
    visibility = pin if len(data) != len(items) else ''
    mapping = encoded({k: meta[k] for k in ['format-version','schemas','current-schema-id',
                                            'partition-specs','default-spec-id','properties'] if k in meta})
    db.execute(f"create or replace view {name} as from iceberg_scan({quote(path)})")
    db.execute(f"create or replace view units_{name} as from iceberg_scan({quote(path)},filename=true)")
    if metrics is None and name in ('orders','lineitem'):
        metrics = local_metrics(db,path)
    return dict(orderBounds=order_bounds(meta,name,data,metrics or {}), name=name, path=str(path), uuid=meta['table-uuid'], snapshot=pin, mapping=mapping,
                files=[[r[1], encoded([r[2:],visibility])] for r in data],
                records=sum(r[-1] for r in data),
                ndv=[[col['name'],col['distinct']] for col in stats if col.get('distinct') is not None])


def workload(db):
    return [r[0] for r in db.execute('select query from tpch_queries() order by query_nr').fetchall()]


def describe(db, sql):
    return [(c[0], str(c[1])) for c in db.sql(sql).description]


def compile_plan(db, sqls, pins, previous, budget, repeats, joint, updates_bp=0, excluded=(), measured=(), varying=False):
    queries = []
    for sql in sqls:
        ast, canonical = db.execute("""select j,json_deserialize_sql(j) from
            (select json_serialize_sql(?) j)""", [sql]).fetchone()
        queries.append(dict(ast=json.loads(ast), canonical=canonical,
                            types=[t for _,t in describe(db,sql)]))
    request = dict(queries=queries, pins=pins, previous=previous, repeats=repeats,
                   joint=joint, varying=varying, excluded=excluded, measured=measured, budget=budget, updatesBp=updates_bp)
    return json.loads(subprocess.check_output([ROOT/'.lake/build/bin/icebergPortfolio'],
                                             input=encoded(request).encode()))


def digest(path):
    with path.open('rb') as f:
        return sha256(f.read()).hexdigest()


def chunks(entry):
    if 'segments' in entry:
        return entry['segments']
    return [dict(file=entry['file'], checksum=entry['checksum'],
                 units=[name for name,_ in entry['target']['files']], filtered=False)]


def payloads(manifest):
    return {s['file'] for entry in manifest.values() for s in chunks(entry)}


def state_sql(folder, entry):
    """Bind immutable segments. Retired units in a mixed segment stay invisible."""
    scans = []
    for s in chunks(entry):
        scan = f"read_parquet({quote(folder/s['file'])})"
        if s['filtered']:
            scan = "(FROM " + scan + " WHERE filename IN (" + ','.join(map(quote,s['units'])) + "))"
        scans.append(scan)
    if len(scans)==1:
        return scans[0]
    return '(' + ' UNION ALL '.join('SELECT * FROM '+s for s in scans) + ')'


def bind_reader(folder, manifest, route, sql):
    dependencies = route.split('+')
    if len(dependencies) not in (1,2):
        raise ValueError('invalid route')
    if len(dependencies)==2:
        sql = sql.replace('@other',state_sql(folder,manifest[dependencies[1]]))
    return sql.replace('@state',state_sql(folder,manifest[dependencies[0]]))


def valid_entry(folder, entry):
    segments = chunks(entry)
    if 'segments' in entry and sha256(encoded(segments).encode()).hexdigest()!=entry['checksum']:
        return False
    if sorted(u for s in segments for u in s['units']) != sorted(f for f,_ in entry['target']['files']):
        return False
    return all((folder/s['file']).is_file() and digest(folder/s['file'])==s['checksum'] for s in segments)


def write_entry(db, folder, action, prior, available):
    """Use only the transfer decisions and SQL returned by Lean."""
    keep, rebuild = set(action['keep']), action['rebuild']
    target = action['target']
    path = folder/(uuid4().hex+'.parquet')
    try:
        if keep and (not rebuild or action.get('delta')):
            segments = []
            for old in chunks(prior):
                live = [u for u in old['units'] if u in keep]
                if live:
                    segments.append(dict(old,units=live,filtered=old['filtered'] or live!=old['units']))
            if rebuild:
                write_build(db,action['delta'],path)
                segments.append(dict(file=path.name,checksum=digest(path),units=rebuild,filtered=False))
            entry = dict(target=target,segments=segments,file=segments[0]['file'],
                         checksum=sha256(encoded(segments).encode()).hexdigest())
            # Compact only when a fragmented scan or dead bytes would otherwise
            # prevent publication. Count full segment sizes including dead rows.
            if len(segments)<=32 and sum((folder/s['file']).stat().st_size for s in segments)<=available:
                return entry
            compact = folder/(uuid4().hex+'.parquet')
            try:
                write_build(db,'FROM '+state_sql(folder,entry),compact)
            except Exception:
                compact.unlink(missing_ok=True)
                raise
            path.unlink(missing_ok=True)
            path = compact
        else:
            write_build(db,action['build'],path)
        return dict(target=target,file=path.name,checksum=digest(path))
    except Exception:
        path.unlink(missing_ok=True)
        raise


def inventory(folder):
    head = folder/'head.json'
    if not head.exists():
        return {}
    manifest = json.loads(head.read_text())
    return {k:v for k,v in manifest.items() if valid_entry(folder,v)}


def witnesses(target):
    if target is None:
        return []
    # Avoid repeating the full bound program and field mapping per file.
    identifier = sha256(encoded([target['uuid'],target['program']]).encode()).hexdigest()
    return [[path,encoded([identifier,visibility])] for path,visibility in target['files']]


def validate(pins, budget, items):
    pin = encoded([(p['name'],p['snapshot']) for p in pins])
    observed = encoded([(p['name'],digest(Path(p['path']))) for p in pins])
    payload = encoded(dict(budget=budget,items=items,pin=pin,observed=observed))
    return json.loads(subprocess.check_output([ROOT/'.lake/build/bin/icebergPortfolio','publish'],
                                               input=payload.encode()))


def refresh(db, folder, pins, sqls, budget, repeats, joint=True, interrupt=False, updates_bp=0, excluded=(), varying=False):
    """Single serialized owner. Retain the old generation until publication."""
    start = perf_counter()
    old = inventory(folder)
    plan = compile_plan(db, sqls, pins, [v['target'] for v in old.values()],
                        budget, repeats, joint, updates_bp, excluded, varying=varying)
    planning = ms(start)
    staged = {}
    while True:
        manifest, log, items, residuals, used, failed = stage(db,folder,old,plan,sqls,budget,staged)
        if failed:
            # Reject the measured overrun and let Lean reassign consumers.
            excluded = (*excluded, failed)
        elif not plan['reprice']:
            break
        measured = [(k,v[0]['bytes']) for k,v in staged.items()]
        t = perf_counter()
        plan = compile_plan(db,sqls,pins,[v['target'] for v in old.values()],
                            budget,repeats,joint,updates_bp,excluded,measured,varying)
        planning += ms(t)
    unused = [v[0] for k,v in staged.items() if k not in manifest]

    # Publish only after every selected route binds and the entire generation fits.
    if validate(pins,budget,items) != used:
        raise RuntimeError("inconsistent publication size")
    if manifest != old or len(excluded) > 0:
        tmp = folder/'head.next'
        tmp.write_text(encoded(manifest))
        if interrupt:
            raise InterruptedError()
        tmp.replace(folder/'head.json')
    peak = sum(f.stat().st_size for f in folder.glob('*.parquet'))
    metadata = (folder/'head.json').stat().st_size if manifest else 0
    live = payloads(manifest)
    for f in folder.glob('*.parquet'):
        if f.name not in live:
            f.unlink()
    plan.pop('actions')
    return residuals, dict(planning_ms=planning, publication_ms=ms(start)-planning,
                           states=log, unused=unused,
                           bytes=used, manifest_bytes=metadata, peak_payload=peak, excluded=excluded, **plan)


def stage(db,folder,old,plan,sqls,budget,staged,measured=None):
    manifest, log, items = {}, [], []
    residuals = sqls.copy()
    used = 0
    for action in plan['actions']:
        target = action['target']
        key = target['id']
        keep, rebuild = action['keep'], action['rebuild']
        prior = old.get(key)
        stable = action['build'] is None
        build_start = perf_counter()
        if key in staged:
            prev, entry = staged[key]
            if target != entry['target']:
                raise RuntimeError("staged producer identity changed")
        elif stable:
            entry = prior
        else:
            print("building",key,[i+1 for i,_ in action["readers"]],flush=True,file=sys.stderr)
            try:
                entry = write_entry(db,folder,action,prior,budget-used)
            except (duckdb.OutOfMemoryException, duckdb.OutOfRangeException) as exc:
                print('build rejected',key,str(exc)[:180],file=sys.stderr)
                return None,None,None,None,None,key
        files = payloads({key:entry})
        fresh = files - (payloads({key:prior}) if prior else set())
        size = sum((folder/f).stat().st_size for f in files)
        written = sum((folder/f).stat().st_size for f in fresh)
        if measured is not None:
            measured[key] = size
        if used + size > budget:
            if not stable and key not in staged:
                for f in fresh:
                    (folder/f).unlink()
            return None,None,None,None,None,key
        items.append(dict(id=key,old=witnesses(prior and prior['target']),
                          target=witnesses(target),sources=action['sources'],bytes=size,
                          checksum=entry['checksum']))
        manifest[key] = entry
        used += size
        log.append(dict(id=key, program=sha256(target['program'].encode()).hexdigest(),
                        reused=stable, written_bytes=written, segments=len(files), consumers=[i+1 for i,r in enumerate(plan['routes']) if key in r.split('+')], bytes=size,
                        build_ms=ms(build_start), kept=len(keep), rebuilt=len(rebuild),
                        withdrawn=action['withdrawn'], fact=action['fact']))
        if key in staged:
            log[-1]['build_ms'] = prev['build_ms']
        staged[key] = log[-1],entry
    # Bind only after every dependency is available, under the same generation.
    for action in plan['actions']:
        for i, reader in action['readers']:
            residuals[i] = bind_reader(folder,manifest,plan['routes'][i],reader)
            residuals[i],_ = resolve_reader(db,residuals[i],sqls[i])
            if describe(db,residuals[i]) != describe(db,sqls[i]):
                raise ValueError((i+1, describe(db,residuals[i]),describe(db,sqls[i]),reader))
    return manifest, log, items, residuals, used, None


def run(db, sql):
    start = perf_counter()
    result = db.execute(sql)
    cols = [(c[0],str(c[1])) for c in result.description]
    rows = result.fetchall()
    return ms(start), cols, rows


def verify(i, ref, actual):
    if ref[1] != actual[1] or len(ref[2]) != len(actual[2]):
        raise AssertionError((i,ref[1],actual[1],len(ref[2]),len(actual[2])))
    for left,right in zip(ref[2],actual[2]):
        for x,y in zip(left,right):
            if x != y and not (isinstance(x,float) and isinstance(y,float)
                               and math.isclose(x,y,rel_tol=1e-12,abs_tol=1e-12)):
                raise AssertionError((i,left,right))


def benchmark(args, folder):
    with connect() as db:
        root = args.fixture.resolve()
        evidence = json.loads((root/'catalog_evidence.json').read_text())
        start = perf_counter()
        pins = [bind(db,n,root/evidence[n]['metadata_file'],evidence[n]['columns']) for n in TABLES]
        templates = workload(db)
        if len(templates) != 22:
            raise RuntimeError("incomplete catalogue")
        binding = ms(start)
        from portfolio_bindings import passes
        report = dict(binding_ms=binding,pins={p['name']:p['snapshot'] for p in pins},
                      seed=args.seed,budget=args.budget,joint=not args.independent,trials=[],
                      updates_bp=args.updates_bp,validation_ms=[],passes=[],bindings=[])
        programs = {}
        for r,(sqls,bindings) in enumerate(passes(templates,args.runs,args.seed)):
            # Only this pass's parameters reach the optimizer. Reject any
            # accidental dependence on them in a retained producer.
            residuals, current = refresh(db,folder,pins,sqls,args.budget,args.runs-r,
                not args.independent,updates_bp=args.updates_bp,varying=True)
            for state in current['states']:
                identity = programs.setdefault(state['id'],state['program'])
                if state['program'] != identity:
                    raise RuntimeError(f"producer changed across bindings: {state['id']}")
            report['passes'].append(current)
            report['bindings'].append(bindings)
            print('pass',r+1,'planning',current['planning_ms'],'publish',current['publication_ms'],
                  'state bytes',current['bytes'],'routes',current['routes'],flush=True)
            # These are explicit metadata pins. A moving catalogue needs a
            # fresh head resolution at the same boundary.
            t = perf_counter()
            if not all(digest(Path(p['path'])) == p['snapshot'] for p in pins):
                raise RuntimeError("pinned metadata changed")
            report['validation_ms'].append(ms(t))
            times = []
            for i,(sql,residual) in enumerate(zip(sqls,residuals),1):
                if (i+r)%2:
                    a,b = run(db,sql),run(db,residual)
                else:
                    b,a = run(db,residual),run(db,sql)
                verify(i,a,b)
                times.append([a[0],b[0]])
            report['trials'].append(times)
            print('22/22', [round(sum(t),2) for t in zip(*times)],flush=True)
        report['planning_ms'] = sum(p['planning_ms'] for p in report['passes'])
        report['publication_ms'] = sum(p['publication_ms'] for p in report['passes'])
        report['bytes'] = max(p['bytes'] for p in report['passes'])
        rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
        report['process_peak_bytes'] = rss if sys.platform == 'darwin' else rss*1024
        if args.output:
            args.output.write_text(json.dumps(report,indent=2)+'\n')


if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('fixture',type=Path)
    p.add_argument('--seed',type=int,default=20261221)
    p.add_argument('--runs',type=int,default=4)
    p.add_argument('--budget',type=int,default=128*1024**2)
    p.add_argument('--independent',action='store_true')
    p.add_argument('--updates-bp',type=int,default=0)
    p.add_argument('--output',type=Path)
    args = p.parse_args()
    if args.runs < 1 or args.budget < 0 or args.updates_bp < 0:
        p.error('invalid runs, budget or update rate')
    with tempfile.TemporaryDirectory() as folder:
        benchmark(args,Path(folder))
