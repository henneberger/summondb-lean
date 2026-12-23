"""Render a foreground latency chart from the online trace."""
import json
from pathlib import Path
import subprocess
import sys

path = Path(sys.argv[1])
data = json.loads(path.read_text())
assert data['budget']==128<<20
colors = ['#465975','#03775f']
ink = '#152740'
svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="1320" height="752">',
       '<rect width="100%" height="100%" fill="#f8fafc"/>']


def label(x,y,s,size=21,color=ink,weight=400,anchor='start'):
    svg.append(f'<text x="{x}" y="{y}" font-family="Arial" font-size="{size}" fill="{color}" font-weight="{weight}" text-anchor="{anchor}">{s}</text>')


def bar(x,y,w,h,fill):
    svg.append(f'<rect x="{x}" y="{y}" width="{w}" height="{h}" rx="4" fill="{fill}"/>')


label(60,58,'ICEBERG   /   SF10     •     128 MiB MATERIALIZED STATE',19,colors[1],700)
label(60,122,'How reuse changes over six passes',48,weight=700)
label(60,168,'Each pass runs 22 TPC-H queries and 4 calendar queries with fresh bindings.',25)
label(60,229,'Foreground seconds per pass',22,weight=700)
arms = ['direct','adaptive']
for i,name in enumerate(['DuckDB','DuckDB + Lean planner']):
    x = 743+i*183
    bar(x,210,21,21,colors[i])
    label(x+32,229,name,22)
groups = [[ [r for r in data[arm]['trace'] if r['epoch']==i] for arm in arms] for i in range(1,data["epochs"]+1)]
if len(groups) != 6:
    from math import ceil
    # Unsmoothed per-pass observations. The same vertical scale is used
    # for direct and adaptive. Reuse has its own panel.
    svg = svg[:2]
    count = len(groups)
    n = sum(len(g) for g,_ in groups)
    label(60,54,'ICEBERG   /   SF10     •     128 MiB MATERIALIZED STATE',19,colors[1],700)
    label(60,115,f'{n:,} requests on a continuous query stream',47,weight=700)
    label(60,157,'Each pass includes all 22 TPC-H templates and four calendar queries with fresh bindings.',23)
    label(60,215,'Foreground seconds per pass',21,weight=700)
    for i,name in enumerate(['DuckDB','DuckDB + Lean planner']):
        x = 743+i*183
        bar(x,197,21,21,colors[i])
        label(x+32,215,name,22)
    def pos(i):
        return 109+i*1124/max(1,count-1)
    values = [[sum(t['ms'] for t in g)/1000 for g in pair] for pair in groups]
    step = max(1,ceil(max(map(max,values))/4))
    def height(y):
        return 475-55*y/step
    for i in range(5):
        y = height(i*step)
        label(89,y+6,str(i*step),18,anchor='end')
        bar(101,y,1142,1,'#ced7df')
    for a in range(2):
        pts = [(pos(i),height(v[a])) for i,v in enumerate(values)]
        coords = ' '.join(f'{x},{y}' for x,y in pts)
        svg.append(f'<polyline points="{coords}" stroke="{colors[a]}" stroke-width="3" fill="none"/>')
        for x,y in pts:
            svg.append(f'<circle cx="{x}" cy="{y}" r="4" fill="{colors[a]}"/>')
    label(60,517,'Queries served from materialized state per pass',20,weight=700)
    for i,(_,g) in enumerate(groups):
        hits = sum(bool(t['hit']) for t in g)
        w = min(20,880/count)
        bar(pos(i)-w/2,604-hits*2.8,w,hits*2.8,colors[1])
        if i==0 or i==count-1 or (i+1)%5==0:
            label(pos(i),628,str(i+1),17,anchor='middle')
            label(pos(i),597-hits*2.8,str(hits),16,colors[1],700,'middle')
    label(45,628,'Pass',17)
else:
    scale = 270000/max(sum(r['ms'] for r in g) for pair in groups for g in pair)
    bar(60,554,1200,2,'#cdd6e1')
    for i,pair in enumerate(groups):
        x = 160+200*i
        for a,g in enumerate(pair):
            t = sum(r['ms'] for r in g)/1000
            h = t*scale
            mid = x+72*a-36
            bar(mid-31,554-h,62,h,colors[a])
            label(mid,543-h,f'{t:.2f}',21,colors[a],700,'middle')
        label(x,592,f'Pass {i+1}',22,weight=700,anchor='middle')
        hits = sum(bool(r['hit']) for r in pair[1])
        label(x,626,f'{hits} of {len(pair[1])} reused',19,colors[1],anchor='middle')
bar(60,652,1200,2,'#cdd6e1')
d,a = [data[k]['elapsed_ms']/1000 for k in arms]
label(60,695,f'Total wall time including worker shutdown     {d:.2f}s direct     /     {a:.2f}s adaptive',24,weight=700)
label(60,731,'Single local HTTP run  •  Independent cache_httpfs caches  •  Adaptive wall time includes result checks',19)
svg.append('</svg>')
subprocess.run(['rsvg-convert','-o',str(path.with_suffix('.png'))],input='\n'.join(svg),text=True,check=True)
