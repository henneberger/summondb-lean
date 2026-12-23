"""Check fresh date intervals against the actual Iceberg reader and validate sampling."""
from portfolio_balanced import *
from portfolio_online import EXE,parsed
from portfolio import bind,encoded
import subprocess

def test(root):
    evidence=json.loads((root/'catalog_evidence.json').read_text())
    with connect() as db:
        templates=workload(db)
        plans=list(cases(templates,40,20261221))
        assert len({r[-1] for r in plans})==len(plans)==880
        pins=[bind(db,t,root/v['metadata_file'],v['columns']) for t,v in evidence.items()
              if t in ('nation','region','orders','lineitem','customer','part','supplier','partsupp')]
        for q in range(1,23):
            group=[(b,s) for _,i,b,_,s in plans if i==q]
            assert [sum(b==k for b,_ in group) for k in range(4)]==[10]*4
            samples=[s for _,s in group[:4]]
            if q in (2,11):
                payload=''.join(encoded(parsed(db,s))+'\n' for s in samples)
                result=subprocess.check_output([EXE,'serve'],input=payload,text=True)
                for sql,reply in zip(samples,result.splitlines(),strict=True):
                    producer,read=json.loads(reply)
                    assert producer==''
                    verify(q,run(db,sql),run(db,read))
                print('Q',q,'single-pass OK',flush=True)
                continue
            if q not in (4,5,6,7,8,12,14): continue
            req=dict(pins=pins,recent=4,previous=[],budget=128<<20,sizes=[],priors=[],excluded=[],
                     cached=[f for p in pins for f,_ in p['files']],
                     history=[dict(query=parsed(db,s),micros=100000,producer=None,busy=False) for s in samples[:2]])
            plan=json.loads(subprocess.check_output([EXE,'learn'],input=encoded(req).encode()))
            if q==6:
                large=dict(req,pins=[dict(p,records=600037902) if p['name']=='lineitem' else p
                                     for p in pins],history=[dict(e,micros=1900000) for e in req['history']])
                assert not json.loads(subprocess.check_output([EXE,'learn'],input=encoded(large).encode()))['actions']
            a,=plan['actions']
            db.execute('create or replace table state as '+a['build'])
            ready=dict(pins=pins,published=[a['target']],examples=plan['examples'],routes=plan['routes'])
            payload=''.join(encoded(v)+'\n' for v in [ready]+[parsed(db,s) for s in samples[2:]])
            result=subprocess.check_output([EXE,'serve'],input=payload,text=True)
            for sql,reply in zip(samples[2:],result.splitlines()[1:],strict=True):
                _,read=json.loads(reply)
                verify(q,run(db,sql),run(db,read.replace('@state','state')))
            print('Q',q,'OK',flush=True)


if __name__=='__main__':
    import sys
    test(Path(sys.argv[1]).resolve())
