"""Shared order scans, exact overlap ownership and serial incremental refresh."""
from pathlib import Path
from tempfile import TemporaryDirectory

from portfolio import connect, digest, refresh, run, verify, workload


def main():
    with connect() as db, TemporaryDirectory() as tmp:
        root = Path(tmp)
        db.execute("""
        CREATE TABLE units_orders AS SELECT *, DATE '1993-07-10' o_orderdate,
          'F' o_orderstatus FROM (VALUES ('a',1,'1-URGENT'),('b',2,'3-MEDIUM'),
          ('b',3,NULL)) t(filename,o_orderkey,o_orderpriority);
        CREATE VIEW orders AS SELECT * EXCLUDE(filename) FROM units_orders;
        CREATE TABLE units_lineitem AS SELECT *, DATE '1994-01-01' l_shipdate,
          DATE '1994-01-02' l_commitdate, DATE '1994-01-02'+days l_receiptdate
          FROM (VALUES ('x',1,11,'MAIL',1),('x',1,11,'SHIP',1),('z',1,12,'MAIL',0),
          ('y',2,12,'SHIP',1),('y',2,11,'MAIL',1),('y',3,NULL,'MAIL',1))
          t(filename,l_orderkey,l_suppkey,l_shipmode,days);
        CREATE VIEW lineitem AS SELECT * EXCLUDE(filename) FROM units_lineitem;
        CREATE TABLE supplier AS FROM (VALUES (11,'alice',9),(12,'bob',9))
          t(s_suppkey,s_name,s_nationkey);
        CREATE TABLE nation AS SELECT 9 n_nationkey,'SAUDI ARABIA' n_name
        """)

        def pin(table, files, version, rows):
            path = root/table
            path.write_text(str((files,version)))
            return dict(name=table,uuid=table,mapping='v1',snapshot=digest(path),path=str(path),
                        files=[[f,v] for f,_,_,v in files],records=rows,ndv=[],
                        orderBounds=[[f,[lo,[hi,rows//len(files)]]] for f,lo,hi,_ in files])

        orders = pin('orders',[('a',1,1,'v'),('b',2,3,'v')],1,1500000)
        dims = [pin('supplier',[],1,10000),pin('nation',[],1,25)]
        queries = [workload(db)[i-1] for i in (4,12,21)]

        def check(files, version, unknown=False):
            lines = pin('lineitem',files,version,6000000)
            if unknown:
                del lines['orderBounds']
            pins = [orders,lines,*dims]
            readers, info = refresh(db,root,pins,queries,128<<20,8,varying=True)
            for q,r in zip(queries,readers,strict=True):
                verify('unit',run(db,q),run(db,r))
            assert all('@state' not in r and 'read_parquet' in r for r in readers)
            return info['states']

        initial = [('x',1,1,'v'),('y',2,3,'v'),('z',1,1,'v')]
        states = check(initial,1)
        assert any(len(s['consumers'])>1 for s in states), states
        assert run(db,queries[2])[2] == [('alice',2)]
        assert all(s['reused'] for s in check(initial,1))
        db.execute("UPDATE units_lineitem SET l_receiptdate=l_commitdate+1 WHERE filename='z'")
        changed = [*initial[:2],('z',1,1,'v2')]
        assert all((s['kept'],s['rebuilt'])==(1,1) for s in check(changed,2))
        assert not run(db,queries[2])[2]
        db.execute("DELETE FROM units_lineitem WHERE filename='z'")
        assert all((s['kept'],s['rebuilt'])==(1,1) for s in check(initial[:2],3))
        assert all(s['rebuilt']==2 for s in check(initial[:2],3,True))
        db.execute("DELETE FROM units_lineitem")
        assert all(s['rebuilt']==2 for s in check([],4))
        print('Shared readers, overlapping lines, NULL priority, changed visibility, removal, missing bounds and empty input OK')


if __name__ == '__main__':
    main()
