"""Paired Iceberg serving latency. Build once on separate catalogue bindings."""
from pathlib import Path
from statistics import mean
from tempfile import TemporaryDirectory
from time import perf_counter
import json
import sys

from portfolio import connect, ms, verify, workload
from portfolio_balanced import cases
from portfolio_http import HttpFixture
from portfolio_online import Materializer, parsed

TAGS = (2, 6, 11, 12, 16)
CAP = 128 << 20
SEED = 20261222


def summarize(report, out):
    trace = report['trace']
    tags = report["tags"]
    scale = report["scale"]
    header = ['| Query | Off ms | On ms | Speedup | State reads |',
              '|---|---:|---:|---:|---:|']
    rows = []
    for tag in (*tags, None):
        subset = [r for r in trace if tag is None or r['q']==tag]
        off,on = (sum(r[k] for r in subset) for k in ('off_ms','on_ms'))
        hits = sum(bool(r['hit']) for r in subset)
        label = f'Q{tag}' if tag else 'All'
        rows.append(f'| {label} | {off:,.2f} | {on:,.2f} | {off/on:.2f}× | {hits}/{len(subset)} |')
    assert len(trace)==4*len(tags) and all(len({json.dumps(r['params'],sort_keys=True)
                                       for r in trace if r['q']==q})==4 for q in tags)
    details = [f'# SF{scale} materializations off and on','',
        f'All {len(trace)} results matched. Total foreground time was {off/1000:.3f} s off and {on/1000:.3f} s on ({off/on:.2f}×).',
        '',*header,*rows,'',
        f"Separate setup took {report['setup_ms']/1000:.2f} s and published {report['bytes']/2**20:.2f} MiB under a 128 MiB cap.",
        f"Source Parquet over HTTP totaled {report['off_http_bytes']/2**30:.2f} GiB off and {report['on_http_bytes']/2**30:.2f} GiB on. Published summaries were read locally.",
        '',
        'Four shuffled passes used four distinct parameter vectors per template. Both arms used the same Lean dispatcher and immediate rewrites, four threads, 8 GB memory and independent 4 GiB cache_httpfs instances. No background learning ran during either measurement. Setup used one original catalogue query per template and the mean off cost for each shape. It ran on a separate connection with its own cache.',
        '',
        'The table sums request times through result fetch, including parsing, dispatch, generation checks and guard execution. Verification and setup are excluded. The on arm compared ordered rows and schema against the off arm. This diagnostic measures prebuilt serving performance.',
        '',f"Q11 returned {sum(r['rows'] for r in trace if r['q']==11)} total rows across the four bindings.",
        '', f'[Raw timings and bindings](sf{scale}.json)']
    if report.get('shared_inputs_only'):
        details[0] = f'# SF{scale} cross-root diagnostic'
        details.insert(2,'This optional diagnostic requires two or more distinct consuming shapes per publication.\n')
    if report.get('generic_only'):
        details.insert(2,'Only generic join and measure factors were eligible for publication.\n')
    print('\n'.join(details))
    (out/f'sf{scale}.md').write_text('\n'.join(details)+'\n')


def main(root, out, shared=False, tags=TAGS, generic=False):
    out.mkdir(parents=True,exist_ok=True)
    report = dict(generic_only=generic,shared_inputs_only=shared,budget=CAP, seed=SEED, cache_mib=4096, threads=4, trace=[])
    with HttpFixture(root) as http, TemporaryDirectory() as folder:
        scale = {600037902:100,6001215:1}[http.catalog['lineitem']['total_records']]
        report.update(scale=scale,tags=tags)
        refs = []
        # Same immutable URLs, independent cache_httpfs and DuckDB instances.
        for phase in ('off','setup','on'):
            with connect() as db:
                db.execute("set memory_limit='8GB'; set max_temp_directory_size='32GB'; set preserve_insertion_order=false")
                http.configure(db,4096)
                pins = http.bind(db)
                worker = Materializer(db,pins,Path(folder),http,CAP,interval=None)
                try:
                    templates = workload(db)
                    if phase == 'off':
                        stream = [x for x in cases(templates,4,SEED) if x[1] in tags]
                        assert len(stream)==len({x[-1] for x in stream})==4*len(tags)
                        assert not set(templates).intersection(x[-1] for x in stream)
                    if phase == 'setup':
                        start = perf_counter()
                        # One unmodified SQL example per shape. Only carry over
                        # mean service costs, never the measured literals or rows.
                        history = []
                        for tag in tags:
                            sql = templates[tag-1]
                            cost = mean(r['off_ms'] for r in report['trace'] if r['q']==tag)
                            history.append((sql,dict(query=parsed(db,sql),micros=round(cost*1000),
                                                     producer=None,busy=False)))
                        worker.learn(0,history,0,prebuild=True,shared_inputs_only=shared,generic_only=generic)
                        manifest,plan = worker.manifest,worker.plan
                        job, = worker.jobs
                        report.update(setup_ms=ms(start),bytes=job['bytes'],states=job['states'],
                                      rejected=job['rejected'])
                        if shared:
                            assert all(len(set(s['consumers']))>=2 for s in job['states'])
                        report['build_sql'] = job['builds']
                        assert job['bytes']<=CAP
                        print('setup',report['setup_ms'],job['bytes'],job['states'],flush=True)
                        continue
                    if phase == 'on':
                        worker.manifest,worker.plan = manifest,plan
                    before = http.stats()['data_bytes']
                    for i,(epoch,q,band,params,sql) in enumerate(stream):
                        result,info = worker.execute(sql)
                        if phase == 'off':
                            assert not info['hit']
                            refs.append(result)
                            report['trace'].append(dict(epoch=epoch,q=q,band=band,params=params,
                                rows=len(result[2]),off_ms=info['ms'],off_rewrite=info['factored']))
                        else:
                            verify(q,refs[i],result)
                            report['trace'][i].update(on_ms=info['ms'],hit=info['hit'],on_rewrite=info['factored'])
                        print(phase,epoch,q,info['ms'],info['hit'],flush=True)
                    assert not worker.jobs
                    report[phase+'_http_bytes'] = http.stats()['data_bytes'] - before
                finally:
                    worker.close()
    (out/f'sf{scale}.json').write_text(json.dumps(report,indent=2)+'\n')
    summarize(report,out)


if __name__ == '__main__':
    main(Path(sys.argv[1]),Path(sys.argv[2]),'--shared-only' in sys.argv[3:],
         tuple(range(1,23)) if '--all' in sys.argv[3:] else TAGS, '--generic-only' in sys.argv[3:])
