"""Render the two-run chart from a completed four-thread layout run."""
import argparse,csv,statistics as st,re,subprocess,html
from pathlib import Path
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('run',type=Path)
parser.add_argument('--iceberg-run',type=Path,help='separate Iceberg measurements from the same fixture')
parser.add_argument('--scale',type=int,required=True)
parser.add_argument('--lineitem-rows',type=int,required=True)
parser.add_argument('--uncompressed', action='store_true', help='render the uncompressed Iceberg v3 benchmark')
args=parser.parse_args()
r=args.run
sf=args.scale
ice_run=args.iceberg_run or r
if r.resolve().parent != ice_run.resolve().parent:
    parser.error('both runs must belong to the same fixture')
stem=f'tpch-sf{sf}'+('-auto' if args.iceberg_run else '')
if args.uncompressed: stem=f'tpch-sf{sf}-uncompressed'
assert sf>0 and args.lineitem_rows>0
b=r/'.lake/build/duckdb-test'
out=Path('benchmark-results')
out.mkdir(exist_ok=True)
rows=list(csv.DictReader((b/'direct-results.csv').open()))
assert len(rows)==44
report_text=(ice_run/'iceberg.md').read_text()
assert 'threads=4' in report_text
ice=report_text.split('### Query ')[1:]
layouts=re.findall(r'Shared fact layout `([a-z]+)`',report_text)
automatic=re.findall(r'Shared scan layouts `([^`]+)`',report_text)
assert (len(layouts),len(automatic)) in [(22,0),(0,22)]
assert len(ice)==22
tab=[]
for q in range(1,23):
 group=[a for a in rows if int(a['query'])==q]
 assert [int(x['run']) for x in group]==[1,2] and ice[q-1].startswith(str(q)+'\n')
 native=[st.median(int(x[k]) for x in group)/1000 for k in ['duckdb_us','execute_us']]
 cold=list(map(float,re.search(r'DuckDB `([.0-9]+) ms` vs. SummonDB `([.0-9]+) ms`',ice[q-1]).groups()))
 tab.append(native+cold)
tot=[sum(a) for a in zip(*tab)]
print(tot)
for j in [0,2]:
 print('wins',sum(a[j+1]<a[j] for a in tab),'over 5%',[(q,round(100*(a[j+1]/a[j]-1),2)) for q,a in enumerate(tab,1) if a[j+1]>1.05*a[j]])
print('Q18',tab[17])
el=[f'<svg xmlns="http://www.w3.org/2000/svg" width="1200" height="1500" viewBox="0 0 1200 1500" role="img" aria-labelledby="tt desc"><title id="tt">TPC-H SF{sf} execution times by query</title><desc id="desc">All 22 queries. Each group compares DuckDB, SummonDB, DuckDB on Iceberg and SummonDB on Iceberg in milliseconds on one linear scale.</desc>']
bg='#081728'
muted='#abc2d7'
white='#f0f6fc'
colors=['#ffbf5e','#51e5ba','#ff907b','#78bdff']
labels=['DuckDB','SummonDB','DuckDB + Iceberg','SummonDB + Iceberg']

def box(x,y,w,h,c,rad=0):
    el.append(f'<rect x="{x:.2f}" y="{y:.2f}" width="{w:.2f}" height="{h:.2f}" rx="{rad}" fill="{c}"/>')

def text(x,y,txt,z,c=white,w=400,a='start',space=0):
    el.append(f'<text x="{x:.2f}" y="{y:.2f}" fill="{c}" font-family="Arial, sans-serif" font-size="{z}" font-weight="{w}" letter-spacing="{space}" text-anchor="{a}">{html.escape(str(txt))}</text>')

box(0,0,1200,1500,bg)
for i,h in enumerate([15,23,31]):
    box(42+12*i,54-h,8,h,colors[1],2)
text(89,54,'SummonDB',30,w=700)
text(1158,53,f'TPC-H   /   SF{sf}   /   4 THREADS',21,muted,700,'end',1)
text(40,120,'Execution time by query',57,w=700,space=-1)
text(1158,117,'Milliseconds  •  Lower is better',23,muted,400,'end')
for i,x in enumerate([42,302,570,860]):
    box(x,149,26,13,colors[i],2)
    text(x+35,163,labels[i],22,white,700)
    text(x+35,199,f'{tot[i]:,.1f} ms total',23,colors[i],700)
box(42,222,1116,1,'#32516a')
maximum=max(map(max,tab))
step=next(v for v in (5,10,15,20,25,30,35,40,50,60,75,80,100,125,150,200,250,300,500,1000,2000) if 5*v>=maximum)
scale=402/(step*5)
box(598,245,1,1118,'#335069')
for col,origin in enumerate([110,683]):
    for tick in range(6):
        x=origin+402*tick/5
        text(x,259,str(tick*step),19,muted,400,'middle')
        box(x,270,1,1088,'#57758d' if not tick else '#1c3348')
    for row in range(11):
        q=col*11+row+1
        top=270+row*99
        el.append(f'<g class="query" id="Q{q}"><title>Query {q}</title>')
        if row:
            box(origin-70,top,548,1,'#233e55')
        text(origin-13,top+56,f'Q{q:02}',22,white,700,'end')
        for i,value in enumerate(tab[q-1]):
            y=top+17+21*i+(3 if i>=2 else 0)
            length=value*scale
            el.append(f'<g class="measurement"><title>Q{q} {labels[i]} {value:.4f} ms</title>')
            box(origin,y-6.5,length,13,colors[i],2)
            text(origin+length+7,y+6.2,f'{value:.1f}',18.5,colors[i],700)
            el.append('</g>')
        el.append('</g>')
box(42,1370,1116,1,'#32516a')
text(42,1408,'22 queries  •  1 warmup + 2 measured runs  •  Same scale for all four bars',22,white,700)
note='Both planners use the Iceberg layouts selected by Lean' if automatic else 'Both planners use the same Iceberg layout per query'
if args.uncompressed: note='Iceberg v3  •  Uncompressed Parquet  •  Same files for both engines'
text(42,1444,'Physical execution only  •  '+note,21,muted)
text(42,1478,f'DuckDB 2.0.1  •  Four threads  •  SF{sf}  •  Unofficial benchmark',20,muted)
el.append('</svg>')
svg=out/f'{stem}.svg';svg.write_text('\n'.join(el))
subprocess.run(['rsvg-convert',str(svg),'-o',str(svg.with_suffix('.png'))],check=True)
if args.uncompressed: raise SystemExit(0)
b=r/".lake/build/duckdb-test"
report=[f'# TPC-H SF{sf} execution times','',f'The same DuckDB 2.0.1 physical executor ran the native DuckDB plans and the plans generated by SummonDB. The Iceberg v3 run used verified catalog evidence for SummonDB. The native and Iceberg tables came from the same SF{sf} data, with {args.lineitem_rows:,} lineitem rows.','','Four threads, one warmup and two measured runs per query. The two-run median is the mean of the two observations. The timer covers physical execution and result collection, excluding statement preparation, binding, planning, lowering and result comparison. Execution order alternated. All query results matched under the benchmark’s comparison rules. This is an unofficial benchmark.','','Times are in milliseconds. Positive deltas indicate higher SummonDB execution times. The per-query target allows up to 5% higher execution time on the same format.','','| Query | DuckDB | SummonDB | Δ native | DuckDB Iceberg | SummonDB Iceberg | Δ Iceberg |','|---|---:|---:|---:|---:|---:|---:|']
for j,(a,c,d,e) in enumerate(tab+[tot]):
 report.append(f'| {("Q"+str(j+1)) if j<22 else "Total"} | {a:.4f} | {c:.4f} | {(c/a-1)*100:+.2f}% | {d:.4f} | {e:.4f} | {(e/d-1)*100:+.2f}% |')
report+=['','## Iceberg layout selection','',
 'Both planners read the same selected tables for each query. Layout preparation and catalog verification are outside the execution timer.','']
if args.iceberg_run:
 assert automatic
 report += [f'Native measurements and plans come from `{r.name}`. Iceberg measurements and plans come from the automatic layout run `{ice_run.name}` on the same fixture. No experimental index was used.', '']
for name,label in [('original','Original order'),('sorted','Order date and ship date'),('yearly','Order year and ship year, then order key')]:
 if layouts: report.append('- '+label+' for '+', '.join('Q'+str(i) for i,v in enumerate(layouts,1) if v==name)+'.')
if automatic:
 report+=['Lean chose the following alternatives from the catalog. Unlisted tables used the original snapshot.','']
 for q,choice in enumerate(automatic,1):
  report.append(f'- Q{q} — {choice}')
report+=['','## Physical plans']
for q in range(1,23):
 report+=['',f'### Q{q}']
 for code,label in [('direct','Native'),('iceberg','Iceberg v3')]:
  b=(ice_run if code=='iceberg' else r)/'.lake/build/duckdb-test'
  for engine,suffix in [('DuckDB','.duckdb.tree'),('SummonDB','.tree')]:
   report+=['',f'#### {label} · {engine}','','```text',(b/f'{code}-q{q}{suffix}').read_text().strip(),'```']
(out/f'{stem}.md').write_text('\n'.join(report)+'\n')
