"""Render the Iceberg results from each policy's paired trace."""
from pathlib import Path
import json
import subprocess

root = Path(__file__).parent
ink, muted, mint, coral, line = '#f3f7fc','#a8bbd0','#59e3bf','#ff957c','#314458'
svg=['<svg xmlns="http://www.w3.org/2000/svg" width="1440" height="1320" viewBox="0 0 1440 1320">']
def rect(x,y,w,h,c,r=0):
    svg.append(f'<rect x="{x}" y="{y}" width="{w}" height="{h}" rx="{r}" fill="{c}"/>')
def label(x,y,t,size=26,color=ink,bold=False,anchor='start',spacing=0):
    svg.append(f'<text x="{x}" y="{y}" fill="{color}" font-family="Arial, sans-serif" font-size="{size}" font-weight="{700 if bold else 400}" text-anchor="{anchor}" letter-spacing="{spacing}">{t}</text>')
def dot(x,y,r,c):
    svg.append(f'<circle cx="{x}" cy="{y}" r="{r}" fill="{c}"/>')
def times(rows):
    return [sum(r[k] for r in rows) for k in ('off_ms','on_ms')]
data=[json.loads((root/n/'sf1.json').read_text()) for n in ['generic','shared','unrestricted']]
assert all(len(d['trace'])==88 and d['scale']==1 for d in data)
shared=data[1]
rect(0,0,1440,1320,'#0b1726')
for i,h in enumerate([13,22,32]):rect(76+12*i,79-h,8,h,mint,3)
label(126,78,'SUMMONDB    /    ICEBERG',24,mint,True,spacing=2)
label(1364,78,'TPC-H   •   22 QUERIES   •   88 REQUESTS',22,muted,True,'end',1)
label(72,170,'Three shared views, six queries',74,ink,True)
label(76,227,f"{shared['bytes']/2**20:.2f} MiB of shared state cut total serving time from 3.67 s to 3.44 s across all 22 queries.",31)
rect(60,275,1320,570,'#122438',26)
label(100,333,'Queries that used shared state',34,ink,True)
label(100,374,'Speedup over the same engine with materializations off',25,muted)
x0=504
scale=336
for n in [1,1.5,2,2.5,3]:
    x=x0+(n-1)*scale
    rect(x-1,438,2,368,'#7990a5' if n==1 else line)
    label(x,422,f'{n:g}×',22,muted,False,'middle')
label(100,422,'VIEW',19,muted,True,spacing=2)
label(1334,422,'SPEEDUP',19,muted,True,'end',2)
for i,s in enumerate(shared['states']):
    a,b=s['consumers']
    y=467+124*i
    if i:rect(100,y-36,1236,1,line)
    label(100,y+36,f'0{i+1}',31,muted,True)
    svg.append(f'<path d="M205 {y} h-10 q-10 0 -10 10 v32 q0 10 10 10 h10" stroke="#7691ab" stroke-width="3" fill="none"/>')
    for j,q in enumerate([a,b]):
        yy=y+52*j
        rows=[r for r in shared['trace'] if r['q']==q]
        off,on=times(rows)
        ratio=off/on
        c=mint if ratio>=1 else coral
        xx=x0+scale*(ratio-1)
        label(228,yy+10,f'Q{q}',30,ink,True)
        label(323,yy+8,f"{sum(bool(r['hit']) for r in rows)}/4 hits",21,muted)
        rect(min(xx,x0),yy-6,abs(xx-x0),12,c,6)
        dot(xx,yy,12,c)
        label(1334,yy+11,f'{ratio:.2f}×',34,c,True,'end')
label(76,913,'All 22 queries by planner policy',36,ink,True)
for x,t in [(625,'OFF'),(794,'ON'),(972,'SPEEDUP'),(1168,'STATE'),(1360,'SETUP')]:
    label(x,966,t,20,muted,True,'end',2)
for i,(d,t) in enumerate(zip(data,['Generic factors only','Shared views only','All candidates'])):
    y=1017+62*i
    off,on=times(d['trace'])
    if i==1:rect(60,y-42,1320,60,'#123533',9)
    label(80,y,t,29,mint if i==1 else ink,True)
    for x,v in zip([625,794,972,1168,1360],[f'{off/1000:.3f} s',f'{on/1000:.3f} s',f'{off/on:.2f}×',f"{d['bytes']/2**20:.2f} MiB",f"{d['setup_ms']/1000:.2f} s"]):
        label(x,y,v,28,mint if i==1 else ink,x==972,'end')
rect(76,1180,1288,2,line)
label(76,1231,'6 million line items   •   4 distinct bindings per query   •   128 MiB cap   •   All results matched',25,muted)
label(76,1274,'Each policy had its own off/on run. Serving times exclude setup. The last policy allows single-query views.',24,muted)
svg.append('</svg>')
path=root/'iceberg-benchmark.svg'
path.write_text('\n'.join(svg))
subprocess.run(['rsvg-convert','-w','2160','-o',str(path.with_suffix('.png')),str(path)],check=True)
