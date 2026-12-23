"""End-to-end catalog, admission, publication and live rebinding on local Iceberg."""
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import subprocess
import sys

from portfolio import TABLES, bind, connect, encoded, quote, resolve_reader, run, stage, validate, verify, workload
from portfolio_balanced import cases
from portfolio_online import EXE, parsed


def test(root):
    catalog = json.loads((root/'catalog_evidence.json').read_text())
    with connect() as db, TemporaryDirectory() as tmp:
        pins = [bind(db,t,root/catalog[t]['metadata_file'],catalog[t]['columns']) for t in TABLES]
        sample = list(cases(workload(db), 4, 20261222))
        def learn(history, **options):
            req = dict(pins=pins,previous=[],sizes=[],excluded=[],budget=128<<20,priors=[],recent=2,
                       cached=[f for pin in pins for f,_ in pin['files']],history=history)
            req.update(options)
            return json.loads(subprocess.check_output([EXE,'learn'],input=encoded(req).encode()))

        # A narrow two-root summary can steal two readers from a
        # three-root alternative. Re-solve before falling back to direct.
        history = [dict(query=parsed(db,s),busy=False,producer=None,micros=50000)
                   for s in workload(db)]
        portfolio = learn(history,prebuild=True,sharedInputsOnly=True)
        routes = portfolio['routes']
        for group in [(4,12,21),(5,7,8),(1,6)]:
            ids = {routes[i-1] for i in group}
            assert len(ids)==1 and 'direct' not in ids, (group,routes)
        for action in portfolio['actions']:
            assert sum(action['target']['id'] in r.split('+') for r in routes)>=2
        assert not learn(history,prebuild=True,sharedInputsOnly=True,budget=0)['actions']

        for roots,marker in [([5,7,8],'sales AS MATERIALIZED'),([4,12,21],'per_order AS'),
                             ([2],'minima AS'),([3],'blocks AS'),([9],'vocabulary AS'),
                             ([11],'inventory_pos'),([16],'DISTINCT'),([18],'PARTITION BY qty')]:
            sqls = [sql for _,i,_,_,sql in sample if i in roots]
            if roots == [18]:
                sqls.sort(key=lambda s: int(s.split('> ')[-1].split(')')[0])>=300,reverse=True)
            examples = sqls[:2*len(roots)]
            # High demand estimate to exercise costly producers in isolation.
            events = [dict(query=parsed(db,s),busy=False,producer=None,micros=500000) for s in examples]
            assert not learn(events[:1])['actions']
            plan = learn(events * (1 if len(roots)>1 else 24))
            action, = plan['actions']
            assert marker in action['build'], (roots,action['build'][:200])
            originals = {e['query']['canonical']:s for e,s in zip(events,examples,strict=True)}
            originals = [originals[e['canonical']] for e in plan['examples']]
            manifest,_,items,_,size,failed = stage(db,Path(tmp),{},plan,originals,128<<20,{})
            assert not failed and size == validate(pins,128<<20,items)
            ready = dict(examples=plan['examples'],routes=plan['routes'],pins=pins,
                         published=[v['target'] for v in manifest.values()])
            fresh = sqls[len(examples):]
            if roots == [11]:
                # Small fixtures can exceed the retained prefix at the native
                # fraction. Include a covered threshold and an exhaustive miss.
                fresh.extend(workload(db)[10].replace("0.0001000000",f)
                             for f in ("0.0010000000","0.0000000000"))
            if roots == [9]:
                fresh.append(workload(db)[8].replace('green','ree'))
            payload = ''.join(encoded(q)+'\n' for q in [ready]+[parsed(db,s) for s in fresh])
            routes = subprocess.check_output([EXE,'serve'],input=payload,text=True).splitlines()[1:]
            hits = 0
            for s,reply in zip(fresh,routes,strict=True):
                key,reader = json.loads(reply)
                file = Path(tmp)/manifest[key]['file']
                reader,ok = resolve_reader(db,reader.replace('@state',f'read_parquet({quote(file)})'),s)
                if "'%ree%'" in s or "0.0000000000" in s:
                    assert not ok and reader == s
                hits += ok
                expected, actual = run(db,s), run(db,reader)
                if roots == [11]:
                    # SQL orders only by value. Two executions of the original
                    # fallback can return different permutations of equal peers.
                    assert [v for _,v in expected[2]] == [v for _,v in actual[2]]
                    for result in (expected,actual):
                        result[2].sort(key=lambda row: (-row[1],row[0]))
                verify(roots,expected,actual)
            assert hits, roots
            print(roots,'verified',len(routes),'fresh bindings,',hits,'covered, bytes',size,flush=True)


if __name__ == '__main__':
    test(Path(sys.argv[1]).resolve())
