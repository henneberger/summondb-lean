"""Run after lake build icebergPortfolio. Exercise the exact Q16 final grain."""
from portfolio import compile_plan, connect, run, verify, workload


def main():
    with connect() as db:
        db.execute("""
            CREATE TABLE units_partsupp AS FROM (VALUES
                ('a',1,7),('b',2,7),('b',2,8),('b',2,9),('b',2,NULL),
                ('a',3,7),('a',4,7),('a',5,7),('a',6,7),('a',7,7)
            ) t(filename,ps_partkey,ps_suppkey);
            CREATE VIEW partsupp AS SELECT * EXCLUDE(filename) FROM units_partsupp;
            CREATE TABLE part AS FROM (VALUES
                (1,'Brand#12','A',49),(2,'Brand#12','A',49),
                (3,'Brand#45','B',14),(4,'Brand#12','MEDIUM POLISHED BRASS',14),
                (5,NULL,'B',14),(6,'Brand#12',NULL,14),(7,'Brand#12','B',NULL)
            ) t(p_partkey,p_brand,p_type,p_size);
            CREATE TABLE supplier AS FROM (VALUES
                (7,'ok'),(8,'ok'),(9,'Customer has Complaints')
            ) t(s_suppkey,s_comment)
        """)
        q = workload(db)[15]
        changed = q.replace('Brand#45', 'Brand#11').replace('MEDIUM POLISHED%', 'A%')
        anti = q.replace('p_size IN', 'p_size NOT IN')
        pins = [dict(name=name, uuid=name, snapshot='v1', mapping='schema',
                     files=[['a','v1'],['b','v1']], records=rows, ndv=[], orderBounds=[])
                for name, rows in [('partsupp', 800000), ('part', 200000), ('supplier', 10000)]]

        def plan(sqls, previous=(), current=pins):
            actions = compile_plan(db, sqls, current, previous, 1 << 20, 12, True,
                                   varying=True)['actions']
            # An independent supplier exclusion lookup can still be eligible.
            return [a for a in actions if a['fact'] == 'partsupp']

        queries = [q, changed, anti]
        action, = plan(queries)
        assert len(action['readers']) == len(queries)
        assert action['rebuild'] == ['whole']
        db.execute('CREATE TABLE summary AS ' + action['build'])
        for i, reader in action['readers']:
            verify(i, run(db, queries[i]), run(db, reader.replace('@state', 'summary')))
        assert run(db, q)[2] == [('Brand#12', 'A', 49, 2)]
        prior = [action['target']]
        stable, = plan([changed], prior)
        assert stable['build'] is None and stable['target'] == action['target']

        # A new supplier, part or fact snapshot can affect any group.
        for pin in pins:
            current = [dict(p, snapshot='v2') if p is pin else p for p in pins]
            fresh, = plan([q], prior, current)
            assert fresh['rebuild'] == ['whole'] and not fresh['keep']
        db.execute("INSERT INTO supplier VALUES (NULL,'Customer Complaints')")
        db.execute('CREATE OR REPLACE TABLE summary AS ' + fresh['build'])
        verify('null exclusion', run(db, q),
               run(db, fresh['readers'][0][1].replace('@state', 'summary')))
        assert not run(db, q)[2]

        assert not plan([q.replace('DISTINCT ', '')])
        assert not plan([q.replace('p_size IN', 'ps_suppkey IN')])
        assert not plan([q.replace('%Customer%Complaints%', '%other%')])
        assert not plan([q.replace('ORDER BY', 'HAVING count(*) > 2 ORDER BY')])
        print('Exact distinct, duplicate suppliers, NULLs, changed filters and pins OK')


if __name__ == '__main__':
    main()
