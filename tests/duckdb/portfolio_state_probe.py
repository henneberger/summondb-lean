"""Offline physical design probe, restricted to the local delete-free SF100 fixture.
No dispatch or admission. Compare Q12 partials to independently saved answers.
"""
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from time import perf_counter

from portfolio import TABLES, bind, connect, ms, quote, run, verify
from portfolio_balanced import decode

def ranges(db,table,key):
    paths=[p for p,_ in table['files']]
    bounds=db.execute("""select file_name,min(stats_min_value::bigint),
        max(stats_max_value::bigint),sum(num_values),count(*)-count(stats_min_value),
        count(*)-count(stats_max_value) from parquet_metadata(?)
        where path_in_schema=? group by file_name order by 2""",[paths,key]).fetchall()
    assert len(bounds)==len(paths)==50 and all(lo and hi and not a and not b
                                               for _,lo,hi,_,a,b in bounds)
    return bounds


def main(root,results):
    catalog=json.loads((root/'catalog_evidence.json').read_text())
    assert catalog['lineitem']['total_records']==600037902
    with connect() as db,TemporaryDirectory() as tmp:
        pins={}
        for t in TABLES:
            path=root/catalog[t]['metadata_file']
            meta=json.loads(path.read_text())
            assert len(meta['snapshots'])==1 and meta['snapshots'][0]['summary']['total-delete-files']=='0'
            pins[t]=bind(db,t,path)
        left=ranges(db,pins['lineitem'],'l_orderkey')
        right=ranges(db,pins['orders'],'o_orderkey')
        assert [(l,h) for _,l,h,*_ in left]==[(l,h) for _,l,h,*_ in right]
        assert all(a[2]<b[1] for a,b in zip(left,left[1:]))
        print('pairs',len(left),'maximum orders per pair',max(r[3] for r in right))
        start=perf_counter()
        rows=0
        for i,(a,b) in enumerate(zip(left,right,strict=True)):
            dest=Path(tmp)/f'unit-{i}.parquet'
            sql="""select l_receiptdate,l_shipmode,
                count(*) filter(where o_orderpriority in ('1-URGENT','2-HIGH')) high_n,
                count(*) filter(where o_orderpriority not in ('1-URGENT','2-HIGH')) low_n
                from read_parquet(?) join read_parquet(?) on l_orderkey=o_orderkey
                where l_commitdate<l_receiptdate and l_shipdate<l_commitdate
                group by 1,2 order by 1,2"""
            rows+=db.execute(f'copy ({sql}) to {quote(dest)} (format parquet,compression zstd)',
                             [a[0],b[0]]).fetchone()[0]
        print('Q12 rows, bytes, local ms',rows,sum(p.stat().st_size for p in Path(tmp).glob('*.parquet')),ms(start))
        answers=(results/'reference.jsonl').read_text().splitlines()
        trace=json.loads((results/'direct.json').read_text())['trace']
        for record,line in zip(trace,answers,strict=True):
            if record['tag']!='Q12': continue
            ref=json.loads(line,object_hook=decode)
            params=record['params']
            modes=params["'MAIL', 'SHIP'"]
            sql=f"""select l_shipmode,sum(high_n) as high_line_count,sum(low_n) as low_line_count
                from read_parquet({quote(Path(tmp)/'unit-*.parquet')}) where l_shipmode in ({modes})
                and l_receiptdate>=date '{params['1994-01-01']}' and l_receiptdate<date '{params['1995-01-01']}'
                group by 1 order by 1"""
            actual=run(db,sql)
            verify('Q12',(0,[tuple(c) for c in ref['cols']],ref['rows']),actual)
            print('Q12 verified pass, local read ms',record['epoch'],actual[0])
        for name,sql in [('supplier',"""select s_suppkey,n_name,n_regionkey,
                (s_comment like '%Customer%Complaints%') complaint
                from supplier left join nation on s_nationkey=n_nationkey order by s_suppkey"""),
                ('part','select p_partkey,p_size,p_brand,p_type,p_mfgr from part order by p_partkey')]:
            dest=Path(tmp)/(name+'.parquet')
            start=perf_counter()
            n=db.execute(f'copy ({sql}) to {quote(dest)} (format parquet,compression zstd)').fetchone()[0]
            print(name,'rows, bytes, local ms',n,dest.stat().st_size,ms(start))


if __name__=='__main__':
    main(Path(sys.argv[1]).resolve(),Path(sys.argv[2]))
