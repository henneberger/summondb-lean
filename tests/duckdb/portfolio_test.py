"""Real snapshot transitions. Run from repository root after lake build icebergPortfolio."""
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from portfolio import TABLES, bind, connect, digest, inventory, refresh, run, verify, workload
from portfolio_fixture import make, STAGES


def check(db, queries, residuals):
    for i,(sql,new) in enumerate(zip(queries,residuals,strict=True),1):
        verify(i,run(db,sql),run(db,new))


def main(root, cache, paths):
    evidence = json.loads((root/'catalog_evidence.json').read_text())
    with connect() as db:
        dims = [bind(db,n,root/evidence[n]['metadata_file'],evidence[n]['columns'])
                for n in TABLES if n != 'lineitem']
        qs = workload(db)
        def update(path, queries=qs, budget=128<<20, **kwargs):
            pin = bind(db,'lineitem',path,evidence['lineitem']['columns'])
            return refresh(db,cache,[*dims,pin],queries,budget,4,varying=True,**kwargs)

        for stage,path in zip(STAGES,paths,strict=True):
            if stage == 'append':
                head = inventory(cache)
                try:
                    update(path,interrupt=True)
                    raise AssertionError('publication should have been interrupted')
                except InterruptedError:
                    assert inventory(cache) == head
            residuals,report = update(path)
            check(db,qs,residuals)
            state = next(s for s in report['states'] if 1 in s['consumers'])
            if stage in ('append','replacement'):
                assert (state['kept'],state['rebuilt']) == (1,1)
                assert state['segments']==2 and 0 < state['written_bytes'] < state['bytes']
            if stage == 'replacement':
                assert state['withdrawn'] == 1
            if stage in ('dv1','dv2'):
                assert state['rebuilt'] == 2
            again,warm = update(path)
            assert warm['idle'] and all(s['rebuilt']==0 for s in warm['states']), warm
            check(db,qs,again)
            print(stage,'22/22 cold + replay',state['kept'],state['rebuilt'],
                  report['bytes'],'bytes',flush=True)

        # Explicit repeated reads above check idle transitions only. The
        # timed workload supplies a new vector for each of the 22 queries.
        # A shifted range can also require changing the stored date grain.
        shifted = qs.copy()
        shifted[0] = shifted[0].replace('1998-09-02','1993-12-31')
        shifted[5] = shifted[5].replace('1994-01-01','1994-03-01')
        residuals,report = update(paths[-1],shifted)
        check(db,shifted,residuals)
        # Same physical files and row counts with a different table UUID.
        # Changing a dimension invalidates only its dependent producers.
        def clone(pin, name):
            obj = json.loads(pin.read_text())
            obj['table-uuid'] = '2867b82f-6562-4c9b-bbe6-a5c9c374b268'
            dest = cache/(name+'.metadata.json')
            dest.write_text(json.dumps(obj))
            return dest

        part = next(k for k,d in enumerate(dims) if d['name']=='part')
        dims[part] = bind(db,'part',clone(Path(dims[part]['path']),'part'),
                          evidence['part']['columns'])
        residuals,report = update(paths[-1],shifted)
        def for_root(q):
            return next(s for s in report['states'] if q in s['consumers'])
        assert for_root(14)['rebuilt'] == 2 and for_root(1)['rebuilt'] == 0
        check(db,shifted,residuals)
        cloned = clone(paths[-1],'lineitem')
        residuals,report = update(cloned,shifted)
        assert for_root(1)['rebuilt'] == 2
        check(db,shifted,residuals)
        print('dimension change and identical-schema UUID collision OK')
        corrupt = next(iter(inventory(cache).values()))
        (cache/corrupt['file']).write_bytes(b'interrupted')
        residuals,report = update(cloned,shifted)
        assert not report['idle']
        check(db,shifted,residuals)
        residuals,report = update(paths[-1],budget=0)
        assert report['bytes']==0 and residuals == qs and not inventory(cache)
        print('shifted bounds, corrupt payload recovery, zero budget OK')



def check_rank_updates():
    """Small reader simulation exercising overlapping orders and partial bands."""
    with connect() as db, TemporaryDirectory() as folder:
        cache = Path(folder)
        db.execute("""
            create table customer as select 1 c_custkey, 'abc' c_name;
            create table lineitem as select i l_orderkey, qty::decimal(15,2) l_quantity
                from (values (1,301),(2,303),(3,305),(4,305),(5,307)) l(i,qty);
            create table units_orders as select 'a' filename, i o_orderkey, 1 o_custkey,
                date '1995-01-01'+i::integer o_orderdate, p::decimal(15,2) o_totalprice
                from (values (1,100),(2,95),(3,90),(4,80),(5,70)) o(i,p);
            create view orders as select * exclude(filename) from units_orders
        """)
        def pin(name, files):
            path = cache/name
            path.write_text(''.join(files))
            return dict(name=name,uuid=name,files=[[f,'v1'] for f in files],
                        snapshot=digest(path),path=str(path),mapping='test',records=10,ndv=[])
        query = workload(db)[17]
        def trial(files, cutoff, limit, reverse=False):
            sql = query.replace('> 300',f'> {cutoff}').replace('LIMIT 100',f'LIMIT {limit}')
            if reverse:
                sql = sql.replace('o_totalprice DESC,\n    o_orderdate',
                                  'o_orderdate DESC,\n    o_totalprice DESC')
                assert 'o_orderdate DESC' in sql
            pins = [pin('customer',['c']),pin('lineitem',['l']),pin('orders',files)]
            answers,plan = refresh(db,cache,pins,[sql],128<<20,4,varying=True)
            assert plan['routes'][0] != 'direct'
            verify(18,run(db,sql),run(db,answers[0]))
            return plan['states'][0]
        assert trial(['a'],300,2)['rebuilt'] == 1
        db.execute("insert into units_orders select 'b', * from orders where o_orderkey in (2,3)")
        s = trial(['a','b'],302,2)
        assert (s['kept'],s['rebuilt']) == (1,1)
        assert trial(['a','b'],304,1,True)['reused']
        db.execute("delete from units_orders where filename='a'")
        s = trial(['b'],301,5)
        assert s['withdrawn'] == 1 and s['rebuilt'] == 0
        print('ranked runs, overlapping orders, partial bands, alternate ranking and withdrawal OK')

if __name__ == '__main__':
    with TemporaryDirectory() as fixture, TemporaryDirectory() as cache:
        main(Path(sys.argv[1]).resolve(), Path(cache), make(Path(fixture)))
    check_rank_updates()
