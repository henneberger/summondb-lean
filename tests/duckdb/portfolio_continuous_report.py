"""Summarize a verified mixed trace without rerunning either arm."""
from collections import Counter
import json
from pathlib import Path
import sys

path = Path(sys.argv[1])
x=json.loads(path.read_text())
d,a=x['direct'],x['adaptive']
jobs=a['jobs']
epochs=x['epochs']
count=26*epochs
assert len(d['trace'])==len(a['trace'])==count
assert x['budget']==128<<20 and all(j['bytes']<=x['budget'] for j in jobs)
assert all((r['tag'],r['epoch'])==(t['tag'],t['epoch']) for r,t in zip(d['trace'],a['trace']))
tags=[f'Q{i}' for i in range(1,23)]+['monthly','annual']
for i in range(1,epochs+1):
    assert Counter(t['tag'] for t in a['trace'] if t['epoch']==i)==Counter(tags+['annual','monthly'])


def row(label,pred):
    ds,ad=[[r for r in k['trace'] if pred(r)] for k in [d,a]]
    u,v=[sum(t['ms'] for t in g)/1000 for g in [ds,ad]]
    h=sum(bool(t['hit']) for t in ad)
    return f'| {label} | {len(ds)} | {u:.3f} | {v:.3f} | {u-v:+.3f} | {h} |'


u,v=[t['elapsed_ms']/1000 for t in [d,a]]
lines=['# SF10 continuous workload','',
       f'All {count:,} answers matched. Direct DuckDB took **{u:.3f} s** and the adaptive arm took **{v:.3f} s** including result verification and worker shutdown. The adaptive arm used {abs(1-v/u):.1%} {"less" if v<u else "more"} wall time.','',
       '![Time and reuse](sf10.png)','','## Foreground seconds','',
       'Positive savings favor the adaptive arm. Foreground totals exclude checks between queries and final shutdown. A hit means a query read materialized state.','']
head=['| Scope | Queries | Direct | Adaptive | Saved | Hits |','|---|---:|---:|---:|---:|---:|']
lines+=head+[row(f'Passes {i}–{min(epochs,i+4)}',lambda r:i<=r['epoch']<i+5) for i in range(1,epochs+1,5)]
lines+=[row('All requests',lambda r:True),row('TPC-H only',lambda r:r['tag'].startswith('Q')),row('Calendar only',lambda r:not r['tag'].startswith('Q'))]
lines+=['','## Worker activity','',
 f"The worker published {sum(len(j['builds']) for j in jobs)} builds in {len(jobs)} cycles. It detected pressure in {sum(j['pressure'] for j in jobs)} cycles and built during {sum(j['pressure'] and bool(j['builds']) for j in jobs)} of them. Peak published state was {max(j['bytes'] for j in jobs)/2**20:.2f} MiB under the fixed 128 MiB cap. Worker cursors recorded {sum(j['cache_hits'] for j in jobs):,} cache hits and {sum(j['cache_misses'] for j in jobs):,} misses.",
 '', '## Per-query totals','']+head
lines+=[row(tag,lambda r:r['tag']==tag) for tag in tags]
lines+=['','[Raw trace](sf10.json) · [Method and analysis](README.md)']
path.with_suffix('.md').write_text('\n'.join(lines)+'\n')
print('\n'.join(lines))
