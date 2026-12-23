"""Check the bound-wire route to the native Iceberg optimizer."""
import json
from pathlib import Path
import subprocess

EXE = Path(__file__).resolve().parents[2]/'.lake/build/bin/icebergPortfolio'


def plan(roots, budget=128 << 20, fail=False):
    pin = dict(name='events',uuid='id',snapshot='v1',mapping='schema',
               files=[['a','1']],records=100000,ndv=[])
    body = dict(pins=[pin],roots=roots,budget=budget,repeats=12)
    result = subprocess.run([EXE,'workload'],text=True,input=json.dumps(body),capture_output=True)
    if fail:
        assert result.returncode and not result.stdout, result
        return
    assert result.returncode == 0, result.stderr
    return json.loads(result.stdout)


def root(scan_id, cutoff):
    # filter (col[1] > 0 AND col[0] > cutoff) over a two-column scan
    return dict(nodes=[[2,0,7,3,0,1,1,0,3,0,0,1,cutoff],[0,scan_id,100000,0,0]],
                scans=[[scan_id,'events']])


if __name__ == '__main__':
    a,b = root(4,2),root(9,8)
    result = plan([a,b])
    assert result['selectedCost'] <= result['baselineCost']
    first,second = result['routes']
    assert first == second and first != 'direct'
    assert any(str(c['offset']) == first and c['consumers']==[0,1] for c in result['candidates'])
    assert plan([a,b],0)['routes']==['direct','direct']
    assert plan([a])['routes']==['direct']
    plan([dict(a,nodes=a['nodes'][:1]),b],fail=True)
    plan([a,dict(b,scans=[[9,'missing']])],fail=True)
    plan([a,dict(b,nodes=[b['nodes'][0],[0,9,100000,0,1]])],fail=True)
    print('Shared bound workload, budget, scan identity, schema and offset isolation OK')
