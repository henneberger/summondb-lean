"""Narrow shared rollup beside an unaffordable dimension. Build icebergPortfolio first."""
import json
import subprocess
from portfolio_online import EXE, calendar, connect, encoded, parsed, run, verify


def main():
    with connect() as db:
        db.execute("""
            CREATE TABLE units_lineitem AS SELECT 'a' filename,
                DATE '1992-01-01' + i::integer l_shipdate, i l_orderkey,
                (i%41)::decimal(15,2) l_extendedprice, (i%7/100)::decimal(15,2) l_discount,
                'RAN'[1+i%3] l_returnflag, 'FO'[1+i%2] l_linestatus FROM range(1200) t(i);
            CREATE VIEW lineitem AS SELECT * EXCLUDE(filename) FROM units_lineitem""")
        wide = """SELECT date_trunc('month',l_shipdate) AS bucket, l_orderkey,
            count(*) AS n FROM lineitem GROUP BY bucket, l_orderkey ORDER BY bucket"""
        requests = [[sql for _, sql in calendar(i)] + [wide] for i in range(2)]
        pin = dict(name='lineitem', uuid='id', snapshot='v1', mapping='schema',
                   files=[['a','v1']], records=60_000_000, ndv=[], orderBounds=[])
        history = [dict(query=parsed(db, sql), micros=100000, producer=None, busy=False)
                   for batch in requests for sql in batch]
        req = dict(pins=[pin], recent=6, previous=[], budget=16<<20, sizes=[], excluded=[],
                   cached=['a'], history=history, priors=[])
        plan = json.loads(subprocess.check_output([EXE, 'learn'], input=encoded(req).encode()))
        action, = plan['actions']
        assert len(action['readers']) == 2 and plan['routes'][2] == 'direct', plan
        assert 'l_orderkey' not in action['build']
        db.execute('CREATE TABLE summary AS ' + action['build'])
        for i, reader in action['readers']:
            verify(i, run(db, requests[-1][i]), run(db, reader.replace('@state', 'summary')))
        print('Shared temporal pair plus independent direct route OK')


if __name__ == '__main__':
    main()
