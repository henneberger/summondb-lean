"""Render the paired Iceberg workload results with librsvg."""
import json
from itertools import accumulate
from pathlib import Path
from statistics import median
import subprocess
from portfolio_report import timing

root = Path(__file__).resolve().parents[2] / 'benchmark-results' / 'portfolio' / 'varying'


def series(scale):
    d = json.loads((root / f'sf{scale}-joint.json').read_text())
    assert len(d['trials']) == 4 and all(len(t) == 22 for t in d['trials'])
    direct, _, _, portfolio = timing(d)
    def cumulative(values):
        return [(v + d['binding_ms'])/1000 for v in accumulate(values)]
    return cumulative(direct), cumulative(portfolio), median(portfolio[1:]), d['bytes']



ink, faint, mint, blue = '#f5f9ff', '#afc1d4', '#57e3be', '#95b8ff'
grid = '#2a4057'
svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="1600" height="1000" viewBox="0 0 1600 1000">',
       '<title>SummonDB TPC-H workload on Iceberg v3</title>',
       '<rect width="1600" height="1000" fill="#0b192a"/>']
add = svg.append


def label(x,y,s,size,color=ink,bold=False,align='start'):
    add(f'<text x="{x}" y="{y}" fill="{color}" font-family="Arial, sans-serif" font-size="{size}" font-weight="{700 if bold else 400}" text-anchor="{align}">{s}</text>')


def line(x,y,x2,y2,color=grid,width=1):
    add(f'<path d="M{x} {y} L{x2} {y2}" stroke="{color}" stroke-width="{width}"/>')


a,b,warm,size = series(10)
label(78,65,'SummonDB',32,mint,True)
label(1520,64,'TPC-H   /   ICEBERG V3   /   22 QUERIES',21,faint,True,'end')
line(80,94,1520,94)
label(76,173,'Four passes, 88 distinct query bindings',64,ink,True)
label(80,222,'Every query gets new parameters on each pass. Totals include planning and building state.',28,faint)
label(80,300,'Cumulative time at SF10',28,ink,True)
label(1520,300,'Lower is better',22,faint,False,'end')
x = [172,510,848,1186]
def y(seconds):
    return 644 - seconds*10.5


for tick in range(0,26,5):
    label(136,y(tick)+7,f'{tick} s',20,faint,False,'end')
    line(158,y(tick),1200,y(tick))
for i,xx in enumerate(x):
    label(xx,681,f'Pass {i+1}',22,faint,False,'middle')
for data,color,name in [(a,blue,'Direct DuckDB'),(b,mint,'SummonDB')]:
    coords = ' '.join(f'{xx},{y(v)}' for xx,v in zip(x,data))
    add(f'<polyline points="{coords}" fill="none" stroke="{color}" stroke-width="6" stroke-linejoin="round"/>')
    for xx,v in zip(x,data):
        add(f'<circle cx="{xx}" cy="{y(v)}" r="8" fill="{color}" stroke="#0b192a" stroke-width="2"/>')
    baseline = 350 if data is a else 520
    label(1236,baseline,name,23,color,True)
    label(1234,baseline+48,f'{data[-1]:.2f} s',45,ink,True)

label(172,y(b[0])-20,f'{b[0]:.2f} s',22,mint,True)
label(172,y(a[0])+35,f'{a[0]:.2f} s',22,blue,True)
line(80,724,1520,724)
metrics = [
    (80, f'{a[-1]/b[-1]:.2f}×', 'overall speedup'),
    (590, f'{warm/1000:.2f} s', 'median later pass¹'),
    (1100, f'{size/2**20:.2f} MiB', 'retained state²'),
]
for xx,value,caption in metrics:
    label(xx,810,value,58,mint,True)
    label(xx,860,caption,30)
for xx in (510,1020):
    line(xx,764,xx,870)
line(80,908,1520,908)
label(80,947,'¹ Passes 2–4 include planning and pin checks.     ² Compressed payload under a 128 MiB budget, excluding working memory.',20,faint)
label(80,978,'DuckDB 2.0.1   /   4 threads   /   Fixed snapshots   /   All results verified   /   Local workload, unaudited',19,faint)
add('</svg>')
path = root/'tpch-iceberg.svg'
path.write_text('\n'.join(svg))
subprocess.run(['rsvg-convert','-w','2400','-o',str(path.with_suffix('.png')),str(path)],check=True)
