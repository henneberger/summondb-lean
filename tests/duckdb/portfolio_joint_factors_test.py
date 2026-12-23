"""Joint admission, two-sided append and withdrawal of bag-valued factors."""
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import subprocess
from portfolio_online import EXE, parsed
from portfolio import compile_plan, bind_reader, encoded, stage, connect, digest, refresh, run, verify


def main():
    with connect() as db, TemporaryDirectory() as tmp:
        folder = Path(tmp)
        db.execute("""
          CREATE TABLE units_x AS FROM (VALUES ('a',1,'A'),('a',1,'A'),
            ('a',2,'B'),('a',NULL,'C')) t(filename,k,g);
          CREATE TABLE units_y AS FROM (VALUES ('b',1,9007199254740993::BIGINT),('b',1,9007199254740993::BIGINT),
            ('b',1,NULL),('b',2,NULL),('b',NULL,5)) t(filename,k,v);
          CREATE VIEW x AS SELECT * EXCLUDE(filename) FROM units_x;
          CREATE VIEW y AS SELECT * EXCLUDE(filename) FROM units_y;
        """)
        qs = ['SELECT a.g, sum(b.v) AS revenue, count(*) AS n, count(b.v) AS nn '
              'FROM x a INNER JOIN y b ON a.k=b.k WHERE a.k > 0 GROUP BY a.g ORDER BY g',
              'SELECT a.g, sum(b.v) AS total FROM x a, y b WHERE a.k=b.k AND b.v >= 1 '
              'GROUP BY a.g ORDER BY g']

        def pin(table, files):
            path = folder/table
            path.write_text(files)
            return dict(name=table,uuid=table,mapping='v1',snapshot=digest(path),path=str(path),
                        files=[[f,'v1'] for f in files],records=1000000,
                        ndv=[['k',2],['g',3],['v',2]])

        def check(xs, ys, cap=128<<20):
            pins = [pin('x',xs),pin('y',ys)]
            readers, info = refresh(db,folder,pins,qs,cap,12,varying=True)
            for q,r in zip(qs,readers,strict=True):
                verify('joint',run(db,q),run(db,r))
            if cap:
                assert len(info['states']) == 2 and all('+' in r for r in info['routes']),info
            else:
                assert not info['states']
            return info['states']

        pins = [pin('x','a'),pin('y','b')]
        history = [dict(query=parsed(db,q),micros=100000,producer=None,busy=False) for q in qs]
        req = dict(pins=pins,recent=2,history=history,previous=[],budget=128<<20,
                   sizes=[],cached=['a','b'],excluded=[],priors=[],prebuild=True)
        def learn(**options):
            data = encoded(dict(req,**options))
            return json.loads(subprocess.check_output([EXE,'learn'],input=data,text=True))

        assert not learn(prebuild=False,history=history[:1])['actions']
        shared = learn(sharedInputsOnly=True)
        assert len(shared['actions'])==2 and all('+' in r for r in shared['routes']),shared
        assert all('+' in r for r in learn(prebuild=False,history=history*6)['routes'])
        # Provision through the benchmark adapter, resume from the live
        # history adapter, then serve a binding neither adapter has seen.
        plan = compile_plan(db,qs,pins,[],req['budget'],12,True,varying=True)
        assert plan['routes'] == learn()['routes']
        assert plan['actions'] == learn()['actions']
        assert all('+' in r for r in plan['routes']),plan
        manifest,_,_,readers,_,failed = stage(db,folder,{},plan,qs,req['budget'],{})
        assert not failed
        published = [v['target'] for v in manifest.values()]
        resumed = learn(previous=published,prebuild=False,history=history*6,cached=[])
        assert resumed['idle'] and resumed['routes'] == plan['routes']
        assert {a['target']['id'] for a in resumed['actions']} == set(manifest)
        assert all(a['build'] is None and not a['rebuild'] for a in resumed['actions'])
        for q,r in zip(qs,readers,strict=True):
            verify('prebuilt',run(db,q),run(db,r))
        fresh = qs[0].replace('> 0','> 1')

        def dispatch(current):
            ready = dict(examples=plan['examples'],routes=plan['routes'],pins=current,
                         published=[v['target'] for v in manifest.values()])
            data = encoded(ready)+'\n'+encoded(parsed(db,fresh))+'\n'
            return json.loads(subprocess.check_output([EXE,'serve'],input=data,text=True).splitlines()[-1])

        key, reader = dispatch(pins)
        verify('fresh',run(db,fresh),run(db,bind_reader(folder,manifest,key,reader)))
        for i in range(2):
            changed = pins.copy()
            changed[i] = dict(pins[i],files=[[pins[i]['files'][0][0],'v2']])
            assert dispatch(changed) is None
        check('a','b')
        assert all(s['reused'] for s in check('a','b'))
        db.execute("INSERT INTO units_x VALUES ('c',1,'A'),('c',3,'D'); "
                   "INSERT INTO units_y VALUES ('d',1,7),('d',3,9)")
        assert all(s['segments']==2 and 0<s['written_bytes']<s['bytes'] for s in check('ac','bd'))
        db.execute("DELETE FROM units_x WHERE filename='a'; DELETE FROM units_y WHERE filename='b'")
        assert all(s['segments']==1 and s['written_bytes']==0 for s in check('c','d'))
        check('c','d',0)
        print('Joint admission, idle reuse, two-sided deltas, withdrawal and zero budget OK')


if __name__ == '__main__':
    main()
