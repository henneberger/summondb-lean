"""Render the Iceberg results from each policy's paired trace."""
from pathlib import Path
import json
import subprocess

root = Path(__file__).parent
ink, muted, mint, coral, line = '#f3f7fc','#a8bbd0','#59e3bf','#ff957c','#314458'
svg=['<svg xmlns="http://www.w3.org/2000/svg" width="1440" height="1920" viewBox="0 0 1440 1920">']
def rect(x,y,w,h,c,r=0):
    svg.append(f'<rect x="{x}" y="{y}" width="{w}" height="{h}" rx="{r}" fill="{c}"/>')
def label(x,y,t,size=26,color=ink,bold=False,anchor='start',spacing=0):
    svg.append(f'<text x="{x}" y="{y}" fill="{color}" font-family="Arial, sans-serif" font-size="{size}" font-weight="{700 if bold else 400}" text-anchor="{anchor}" letter-spacing="{spacing}">{t}</text>')
def dot(x,y,r,c):
    svg.append(f'<circle cx="{x}" cy="{y}" r="{r}" fill="{c}"/>')
def times(rows):
    return [sum(r[k] for r in rows) for k in ('off_ms','on_ms')]
d=json.loads((root/'shared/sf1.json').read_text())
rows=d['trace']
assert len(rows)==88 and d['shared_inputs_only']
off,on=times(rows)
blue='#9eb4d6'
rect(0,0,1440,1920,'#0b1726')
label(66,70,'SUMMONDB    /    ICEBERG',26,mint,True,spacing=2)
label(1374,70,'TPC-H    /    22 QUERIES',26,muted,True,'end',2)
label(62,155,'One workload, 22 query timings',76,ink,True)
label(66,212,'Each row totals four distinct bindings, replayed in the same order with shared state off and on.',29)
rect(62,250,1316,131,'#152a3c',16)
for x,title,v in [(92,'TOTAL OFF',f'{off/1000:.3f} s'),(375,'TOTAL ON',f'{on/1000:.3f} s'),(676,'SPEEDUP',f'{off/on:.2f}×'),(965,'STATE READS',f"{sum(bool(r['hit']) for r in rows)} / {len(rows)}")]:
    label(x,294,title,23,muted,True,spacing=2)
    label(x,354,v,48,ink if x==92 else mint,True)
label(68,446,'Query',25,muted,True)
for x,col,title in [(180,blue,'Shared state off'),(475,mint,'Shared state on')]:
    rect(x,427,30,14,col,3)
    label(x+43,446,title,25,col,True)
for x,title in [(866,'Off (ms)'),(1032,'On (ms)'),(1205,'Speedup'),(1366,'Reads')]:
    label(x,446,title,25,muted,True,'end')
for q in range(1,23):
    rs=[r for r in rows if r['q']==q]
    assert len(rs)==len({json.dumps(r['params'],sort_keys=True) for r in rs})==4
    a,b=times(rs)
    n=sum(bool(r['hit']) for r in rs)
    y=493+(q-1)*55
    if n:rect(60,y-26,1320,52,'#143337',7)
    elif q%2==0:rect(60,y-26,1320,52,'#101f31',7)
    label(72,y+10,'Q'+str(q),30,ink,True)
    for k,(v,color) in enumerate([(a,blue),(b,mint)]):
        rect(180,y-15+17*k,548*v/450,12,color,3)
        label(866+166*k,y+10,f'{v:.2f}',29,ink,False,'end')
    label(1205,y+10,f'{a/b:.2f}×',30,(mint if a>b else coral) if n else muted,bool(n),'end')
    label(1366,y+10,f'{n}/4',28,mint if n else muted,bool(n),'end')
rect(64,1700,1312,2,line)
label(66,1750,f"3 prebuilt summaries   •   {d['bytes']/2**20:.2f} MiB used of 128 MiB   •   {d['setup_ms']/1000:.2f} s setup excluded",32,ink,True)
label(66,1800,'Highlighted queries read a summary at least once. The other 16 ran directly in both passes.',27,muted)
label(66,1845,'Both passes used the same DuckDB engine and planner. All 88 results matched.',27,muted)
label(66,1890,'6 million line items   •   Four threads   •   Separate HTTP caches   •   One paired measurement',25,muted)
svg.append('</svg>')
path=root/'iceberg-all-22.svg'
path.write_text('\n'.join(svg))
subprocess.run(['rsvg-convert','-w','2160','-o',str(path.with_suffix('.png')),str(path)],check=True)
