"""One foreground cursor and one serial background builder on the same DB.

This benchmark frontend accepts only the local TPC-H catalogue and the
temporal SELECT fragment. Lean owns matching, learning and admission.
"""
import argparse
from collections import deque
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
from datetime import date, timedelta
import json
from pathlib import Path
from random import Random
import subprocess
import sys
import tempfile
from threading import Event, Lock
from time import perf_counter

from portfolio import (ROOT, connect, describe, digest, encoded, ms, quote, run,
                       bind_reader, payloads, resolve_reader, stage, validate, verify, workload)
from portfolio_http import HttpFixture
from portfolio_bindings import passes

EXE = ROOT/'.lake/build/bin/icebergPortfolio'


def parsed(db, sql):
    ast, canonical = db.execute("""select j,json_deserialize_sql(j) from
        (select json_serialize_sql(?) j)""", [sql]).fetchone()
    return dict(canonical=canonical, ast=json.loads(ast),
                types=[t for _,t in describe(db,sql)])


def cached_sources(db):
    # Report files with at least one cached block. Lean prices partial coverage.
    paths = {p for p, in db.execute("""
        select distinct original_remote_path from cache_httpfs_cache_status_query()
        where end_offset > start_offset""").fetchall()}
    return sorted(paths)


class Materializer:
    def __init__(self, db, pins, folder, http, budget, interval=6, window=96):
        self.db, self.pins, self.folder = db, pins, folder
        self.http, self.budget = http, budget
        self.history = deque(maxlen=window)
        self.interval = interval
        self.completed = self.last = 0
        self.manifest, self.plan = {}, None
        self.measured = {}
        self.generation, self.loaded = 0, -1
        self.lock = Lock()
        self.building = Event()
        self.leased, self.retired = set(), set()
        self.jobs = []
        self.worker = ThreadPoolExecutor(max_workers=1)
        self.future = None
        self.dispatch = subprocess.Popen([EXE,'serve'],stdin=subprocess.PIPE,
                                         stdout=subprocess.PIPE,text=True)

    def request(self, obj):
        self.dispatch.stdin.write(encoded(obj)+'\n')
        self.dispatch.stdin.flush()
        return json.loads(self.dispatch.stdout.readline())

    @contextmanager
    def acquire(self):
        # A single foreground cursor pins the immutable generation until
        # result fetching finishes. No lock is held during DuckDB work.
        with self.lock:
            manifest, plan, version = self.manifest, self.plan, self.generation
            self.leased = payloads(manifest)
        try:
            yield manifest,plan,version
        finally:
            with self.lock:
                self.leased.clear()
                self.collect()

    def collect(self):
        for name in self.retired - self.leased:
            (self.folder/name).unlink(missing_ok=True)
            self.retired.remove(name)

    def execute(self, sql):
        start = perf_counter()
        busy = self.building.is_set()
        q = parsed(self.db,sql)
        with self.acquire() as (manifest,plan,version):
            if manifest:
                if not all(digest(Path(p['path'])) == p['snapshot'] for p in self.pins):
                    raise RuntimeError('immutable pin changed')
                if version != self.loaded:
                    self.request(dict(examples=plan['examples'],routes=plan['routes'],
                                      published=[v['target'] for v in manifest.values()],
                                      pins=self.pins))
                    self.loaded = version
            elif self.loaded >= 0:
                self.request(dict(examples=[],routes=[],published=[],pins=[]))
                self.loaded = -1
            route = self.request(q)
            hit = route if route and route[0] else None
            statement = route[1] if route else sql
            if hit:
                statement = bind_reader(self.folder,manifest,hit[0],hit[1])
                statement, covered = resolve_reader(self.db, statement, sql)
                if not covered:
                    route = hit = None
            result = run(self.db,statement)
        # No query or timing is observable by the learner before completion.
        self.completed += 1
        self.history.append((sql,dict(query=q,micros=round(result[0]*1000),
                                      producer=hit[0] if hit else None,busy=busy or self.building.is_set())))
        if self.future and self.future.done():
            self.future.result()
            self.future = None
        if self.interval is not None and self.future is None and self.completed-self.last >= self.interval * (self.plan['cadence'] if self.plan else 1):
            recent = self.completed - self.last
            self.last = self.completed
            self.future = self.worker.submit(self.learn,self.last,list(self.history),recent)
        return result,dict(ms=ms(start),factored=bool(route and not hit),hit=hit[0] if hit else None,generation=version)

    def learn(self, at, history, recent, *, prebuild=False, shared_inputs_only=False, generic_only=False):
        start = perf_counter()
        with self.db.cursor() as bg:
            cached = cached_sources(bg)
            original = {e['query']['canonical']:s for s,e in history}
            old = self.manifest
            sizes = list(self.measured.items())
            request = dict(pins=self.pins,prebuild=prebuild,sharedInputsOnly=shared_inputs_only,genericOnly=generic_only,recent=recent,history=[e for _,e in history],
                           previous=[v['target'] for v in old.values()],
                           budget=self.budget,sizes=sizes,cached=cached,excluded=[],
                           priors=self.plan['priors'] if self.plan else [])
            staged = {}
            while True:
                plan = json.loads(subprocess.check_output([EXE,'learn'],input=encoded(request).encode()))
                sqls = [original[q['canonical']] for q in plan['examples']]
                if any(a['build'] for a in plan['actions']):
                    self.building.set()
                try:
                    new,log,items,_,used,failed = stage(bg,self.folder,old,plan,sqls,self.budget,staged,self.measured)
                finally:
                    self.building.clear()
                if not failed:
                    break
                request['excluded'].append(failed)
                request['sizes'] = list(self.measured.items())
            if new != old:
                if validate(self.pins,self.budget,items) != used:
                    raise RuntimeError('invalid publication')
                tmp = self.folder/'head.next'
                tmp.write_text(encoded(new))
            with self.lock:
                if new != old:
                    tmp.replace(self.folder/'head.json')
                    self.manifest = new
                    self.retired |= payloads(old) - payloads(new)
                    self.collect()
                self.plan = plan
                self.generation += 1
            unused = payloads({k:v for k,(_,v) in staged.items()}) - payloads(old) - payloads(new)
            for name in unused:
                (self.folder/name).unlink(missing_ok=True)
            stats = self.http.stats(bg)
            self.jobs.append(dict(observed=at, published=self.completed,ms=ms(start),
                rejected=request["excluded"],slowdown=plan['slowdown'],cadence=plan['cadence'],pressure=plan['pressure'],deferred=plan['deferred'],
                cached_files=len(cached),cold=plan['cold'],counts=plan['counts'],bytes=used,
                cache_hits=stats['cache_hits'],cache_misses=stats['cache_misses'],
                hit_bytes=stats['hit_bytes'],miss_bytes=stats['miss_bytes'],
                states=[dict(id=s['id'],bytes=s['bytes'],reused=s['reused'],
                             consumers=s['consumers'],build_ms=s['build_ms']) for s in log],
                builds=[a['build'] for a in plan['actions'] if a['build'] is not None]))

    def close(self):
        self.worker.shutdown(wait=True)
        self.dispatch.stdin.close()
        self.dispatch.wait()
        if self.future:
            self.future.result()


def calendar(i):
    start = date(1992,1,1)+timedelta(days=(29*i)%1840)
    end = start+timedelta(days=400+i)
    flag = 'RAN'[i%3]
    for name,grain,fields in [('monthly','month','sum(l_extendedprice) AS revenue, count(*) AS n'),
                              ('annual','year','avg(l_discount) AS avg_disc')]:
        yield name,(f"SELECT date_trunc('{grain}',l_shipdate) AS bucket, {fields} FROM lineitem "
                    f"WHERE l_shipdate >= DATE '{start}' AND l_shipdate < DATE '{end}' "
                    f"AND l_linestatus = 'F' AND l_returnflag = '{flag}' GROUP BY bucket ORDER BY bucket")


def stream(db, seed, epochs):
    rng = Random(seed+1)
    for epoch,(sqls,_) in enumerate(passes(workload(db),epochs,seed)):
        order = list(enumerate(sqls,1))
        if epochs>8:
            rng.shuffle(order)
        for i,sql in order:
            yield epoch+1,f'Q{i}',sql
            if i in (4,14):
                for tag,extra in calendar(2*epoch+int(i==14)):
                    yield epoch+1,tag,extra


def experiment(args, expected=None):
    adaptive = expected is not None
    with HttpFixture(args.fixture) as http, connect() as db, tempfile.TemporaryDirectory() as folder:
        http.configure(db,args.http_mib)
        pins = http.bind(db)
        start = perf_counter()
        learner = Materializer(db,pins,Path(folder),http,args.budget,args.interval,args.window) if adaptive else None
        records, reference = [], []
        try:
            for epoch,tag,sql in stream(db,args.seed,args.epochs):
                if adaptive:
                    actual,info = learner.execute(sql)
                    refsql,ref = expected[len(records)]
                    assert sql == refsql
                    verify(tag,ref,actual)
                else:
                    ref = run(db,sql)
                    reference.append((sql,ref))
                    info = dict(ms=ref[0],hit=None,generation=0)
                records.append(dict(epoch=epoch,tag=tag,**info))
                if len(records)%26==0:
                    group = [r for r in records if r['epoch']==epoch]
                    print('adaptive' if adaptive else 'direct',epoch,round(sum(r['ms'] for r in group)),
                          'ms',sum(bool(r['hit']) for r in group),'hits',flush=True)
            foreground = ms(start)
        finally:
            if learner:
                learner.close()
        elapsed = ms(start)
        if adaptive:
            assert len(records) == len(expected)
        return dict(foreground_ms=foreground,elapsed_ms=elapsed,trace=records,
                    jobs=learner.jobs if learner else [],http=http.stats(db)),reference


def live(args):
    """One trusted catalogue SELECT per JSON line until EOF.

    No pass count, lookahead or reference retention. Bound job telemetry
    as well as demand history for connections that stay open indefinitely.
    """
    with HttpFixture(args.fixture) as http, connect() as db, tempfile.TemporaryDirectory() as folder:
        http.configure(db,args.http_mib)
        learner = Materializer(db,http.bind(db),Path(folder),http,args.budget,args.interval,args.window)
        learner.jobs = deque(maxlen=16)
        try:
            for line in sys.stdin:
                req = json.loads(line)
                sql = req['sql']
                statements = db.extract_statements(sql)
                if len(statements)!=1 or statements[0].type.name!='SELECT':
                    raise ValueError('expected a single trusted catalogue SELECT')
                (_,columns,rows),info=learner.execute(sql)
                print(json.dumps(dict(id=req.get('id'),columns=columns,rows=rows,**info),
                                 default=str),flush=True)
        finally:
            learner.close()


if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('fixture',type=Path)
    p.add_argument('--budget',type=int,default=128<<20)
    p.add_argument('--http-mib',type=int,default=4096)
    p.add_argument('--epochs',type=int,default=40)
    p.add_argument('--seed',type=int,default=20261221)
    p.add_argument('--interval',type=int,default=6)
    p.add_argument('--window',type=int,default=156)
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument('--output',type=Path)
    mode.add_argument('--live',action='store_true')
    args = p.parse_args()
    if min(args.interval,args.window)<2 or args.budget<0:
        p.error('invalid interval, history or state limit')
    if args.live:
        live(args)
        sys.exit(0)
    direct,ref = experiment(args)
    assert len({s for s,_ in ref}) == len(ref)
    adaptive,_ = experiment(args,ref)
    args.output.write_text(json.dumps(dict(epochs=args.epochs,seed=args.seed,budget=args.budget,http_mib=args.http_mib,
        interval=args.interval,window=args.window,direct=direct,adaptive=adaptive),indent=2)+'\n')
    print('elapsed ms including drain',direct['elapsed_ms'],adaptive['elapsed_ms'])
