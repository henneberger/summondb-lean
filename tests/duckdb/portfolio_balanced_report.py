"""Summarize complete, verified pairs. No exclusions or trimming of slow cases."""
from collections import Counter
from pathlib import Path
import json
import statistics
import sys

source,output,fixture=map(Path,sys.argv[1:4])
catalog=json.loads((fixture/'catalog_evidence.json').read_text())
assert catalog['lineitem']['total_records']==600037902 and catalog['orders']['total_records']==150000000
output.mkdir(parents=True,exist_ok=True)
d,a=[json.loads((source/(arm+'.json')).read_text()) for arm in ('direct','adaptive')]
quick='--quick' in sys.argv[4:]
tags=[2,6,11,12,16] if quick else list(range(1,23))
width=len(tags)
n=len(d['trace'])//width
assert n>=4 and n%4==0 and len(d['trace'])==len(a['trace'])==n*width
for u,v in zip(d['trace'],a['trace']):
    assert all(u[k]==v[k] for k in ('tag','epoch','band','params','rows'))
for arm in [d,a]:
    for i in range(1,n+1):
        assert sorted(int(r['tag'][1:]) for r in arm['trace'] if r['epoch']==i)==tags
for q in tags:
    rs=[r for r in d['trace'] if r['tag']==f'Q{q}']
    assert len({json.dumps(r['params'],sort_keys=True) for r in rs})==n
    assert Counter(r['band'] for r in rs)=={k:n//4 for k in range(4)}
assert all(j['bytes']<=128<<20 for j in a['jobs'])


def times(pred):
    groups=[[r for r in arm['trace'] if pred(r)] for arm in (d,a)]
    return [sum(r['ms'] for r in g)/1000 for g in groups]+[sum(bool(r['hit']) for r in groups[1])]


def line(label,vals):
    u,v,h=vals
    return f'| {label} | {u:.2f} | {v:.2f} | {u/v:.2f}× | {h} |'


pairs=[times(lambda r:r['tag']==f'Q{i}') for i in tags]
ratios=[u/v for u,v,_ in pairs]
direct,adaptive,hits=times(lambda _:True)
omit=[(direct-u)/(adaptive-v) for u,v,_ in pairs]
wall,learned=[arm['elapsed_ms']/1000 for arm in [d,a]]
peak=max(j['bytes'] for j in a['jobs'])/2**20
header=['| Scope | Direct s | Adaptive s | Speedup | Reads from state |','|---|---:|---:|---:|---:|']
report=['# SF100 five-template quick check' if quick else '# SF100 balanced workload','',
    f'All {width*n:,} results matched across {n} shuffled passes. Each template has {n} distinct binding vectors. Wall time including reference handling and worker shutdown was {wall:.2f} s direct and {learned:.2f} s adaptive ({wall/learned:.2f}×).','',
    f'The equal-weight geometric mean of the {width} foreground speedups was {statistics.geometric_mean(ratios):.2f}×. {sum(r>1 for r in ratios)} of {width} templates ran faster. Omitting one template at a time from the measured totals gives {min(omit):.2f}× to {max(omit):.2f}×. This is an arithmetic sensitivity check with the original scheduling decisions.','',
    f'The planner used single-query rewrites for {sum(bool(r.get("factored")) for r in a["trace"])} requests and materialized state for {hits}. Peak published state was {peak:.2f} MiB under the fixed 128 MiB cap. The direct and adaptive arms received {d["http"]["data_bytes"]/2**30:.1f} and {a["http"]["data_bytes"]/2**30:.1f} GiB of Parquet payload over loopback HTTP.','',
    '## Foreground totals','']+header+[line(f'Q{i}',pair) for i,pair in zip(tags,pairs)]+[line('All', [direct,adaptive,hits])]
report+=['','## Continuous execution','']+header
for i in range(1,n+1,4):
    report.append(line(f'Passes {i}–{i+3}',times(lambda r:i<=r['epoch']<i+4)))
report+=['','## Date intervals','',
         'Includes Q6 and Q12. Other filters also vary.' if quick else 'Includes Q4, Q5, Q6, Q10, Q12, Q14, Q15 and Q20. Other filters also vary, so this is descriptive.','']+header
for b,label in enumerate(['1–7 days','28–92 days','180–365 days','540–1,460 days']):
    report.append(line(label,times(lambda r:r['band']==b and int(r['tag'][1:]) in (4,5,6,10,12,14,15,20))))
report+=['','[Paired measurements](sf100.json)']
(output/'sf100.md').write_text('\n'.join(report)+'\n')
(output/'sf100.json').write_text(json.dumps(dict(scale=100,templates=tags,fixture=catalog,epochs=n,budget=128<<20,http_mib=4096,direct=d,adaptive=a),indent=2)+'\n')
print('\n'.join(report))
