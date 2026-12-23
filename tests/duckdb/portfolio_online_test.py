"""Deterministic online planner tests. Run after lake build icebergPortfolio."""
import json
import subprocess
from portfolio_online import EXE, calendar, connect, encoded, parsed, run, verify


def main():
    pin = dict(name='lineitem',uuid='id',snapshot='snapshot',mapping='schema',
               files=[['a','v1']],records=60_000_000,ndv=[])
    with connect() as db:
        db.execute("""create table units_lineitem as
          select 'a' filename, date '1992-01-01'+i::integer l_shipdate,
            (i%41)::decimal(15,2) l_extendedprice, (i%7/100)::decimal(15,2) l_discount,
            'RAN'[1+i%3] l_returnflag, 'FO'[1+i%2] l_linestatus
          from range(1200) t(i);
          create view lineitem as select * exclude(filename) from units_lineitem""")
        def learn(sqls, **options):
            req = dict(pins=[pin],recent=6,previous=[],budget=128<<20,sizes=[],excluded=[],
                       cached=['a'],history=[dict(query=parsed(db,s),micros=100000,
                                                         producer=None) for s in sqls])
            req.update(options)
            req.setdefault("priors", [])
            for event in req["history"]:
                event.setdefault("busy", False)
            return json.loads(subprocess.check_output([EXE,'learn'],input=encoded(req).encode()))

        history = [sql for i in range(2) for _,sql in calendar(i)]
        assert not learn(history[:2])['actions']
        assert not learn(history,budget=0)['actions']
        assert learn(history,cached=[])['cold'] > 0 and not learn(history,cached=[])['actions']
        plan = learn(history)
        action, = plan['actions']
        assert len(action['readers']) == 2
        assert "WHERE l_linestatus = 'F'" in action['build'], action['build']
        assert 'l_returnflag =' not in action['build'] and 'date_trunc' not in action['build']
        db.execute('create table summary as '+action['build'])
        ready = dict(pins=[pin],published=[action['target']],examples=plan['examples'],
                     routes=plan['routes'])
        # Once all direct samples age out, keep the measured producer
        # instead of cycling between broad and filtered summaries.
        hot = learn([], priors=plan['priors'],previous=ready['published'], sizes=[[action['target']['id'],50000]],
                    history=[dict(query=parsed(db,sql),micros=4000,producer=action['target']['id'])
                             for i in range(8) for _,sql in calendar(i)])
        retained, = hot['actions']
        assert retained['target'] == action['target'] and retained['build'] is None
        assert hot['priors'] == plan['priors']
        slower = learn([],priors=plan['priors'],previous=ready['published'],
                       history=[dict(query=parsed(db,sql),micros=130000,producer=action['target']['id'])
                                for sql in history])
        assert not slower['actions']
        busy = learn([],history=[dict(query=parsed(db,sql),micros=900000 if i>1 else 100000,
                                      busy=i>1,producer=None) for i,sql in enumerate(history)])
        assert busy['baselineUs'] == 400000 and busy['pressure'] and not busy['actions']
        mild = learn([],history=[dict(query=parsed(db,sql),micros=160000 if i>1 else 100000,
                                      busy=i>1,producer=None) for i,sql in enumerate(history)])
        assert mild['pressure'] and mild['actions'] == [action]
        contended = learn([],history=[dict(query=parsed(db,sql),micros=900000,
                                           busy=True,producer=None) for sql in history])
        assert not contended['actions'] and not contended['priors']
        # Two independent producers fit. The shared producer benefits
        # more consumers, then survives a pause before the next build.
        db.execute('alter table units_lineitem add column l_commitdate date')
        db.execute('create or replace view lineitem as select * exclude(filename) from units_lineitem')
        second = [s.replace('l_shipdate','l_commitdate') for s in history[::2]]
        first = learn(history+second)
        assert len(first['deferred']) == 1 and first['actions']==[action]
        both = history+second
        pressure_events = [dict(query=parsed(db,sql),micros=900000 if i>=6 else 100000,
                                busy=i>=6,producer=None) for i,sql in enumerate(both+second)]
        paused = learn([],previous=ready['published'],recent=2,history=pressure_events)
        assert paused['pressure'] and len(paused['deferred'])==1
        kept, = paused['actions']
        assert kept['build'] is None and kept['target']==action['target']
        assert paused['routes'][-1]=='direct'
        resumed = learn([],previous=ready['published'],recent=2,
                        history=pressure_events+pressure_events[4:6])
        assert not resumed['pressure'] and len(resumed['actions'])==2
        assert len([a for a in resumed['actions'] if a['build']])==1
        fresh = [sql for _,sql in calendar(2)]
        drift = [s.replace("= 'F'","= 'O'") for s in fresh]
        def lookup(config, queries):
            data = ''.join(encoded(q)+'\n' for q in [config, *(parsed(db,s) for s in queries)])
            out = subprocess.check_output([EXE,'serve'],input=data,text=True)
            return [json.loads(line) for line in out.splitlines()[1:]]
        results = lookup(ready, fresh+drift)
        for sql,(_,rewrite) in zip(fresh,results[:2],strict=True):
            verify('new dates',run(db,sql),run(db,rewrite.replace('@state','summary')))
        assert results[2:] == [None,None]
        assert lookup(dict(ready,pins=[dict(pin,files=[['a','v2']])]), fresh)==[None,None]
        assert all(' WHERE ' not in a['build'] for a in learn(history+drift)['actions'])
        assert not learn(fresh,previous=ready['published'])['actions']
        # Customer revenue. Duplicates on both sides of the join, two
        # order files, a null measure and an exclusive upper boundary.
        from portfolio import workload
        db.execute("""
          drop view lineitem;
          create table lineitem as select l_orderkey, l_returnflag,
              price::decimal(15,2) l_extendedprice, 0.11::decimal(15,2) l_discount
            from (values (1,'R',100),(2,'R',50),(2,'A',5000),(3,'R',null),(4,'R',200))
              t(l_orderkey,l_returnflag,price);
          create table units_orders as select * from (values
            ('a',1,10,date '1993-10-12'),('b',2,10,date '1993-11-01'),
            ('b',3,11,date '1993-11-02'),('a',4,10,date '1994-01-01'))
            t(filename,o_orderkey,o_custkey,o_orderdate);
          create view orders as select * exclude(filename) from units_orders;
          create table customer as select c_custkey,'test' c_name,1 c_acctbal,'a' c_address,
            'p' c_phone,'c' c_comment,1 c_nationkey from (values(10),(10),(11)) t(c_custkey);
          create table nation as select 1 n_nationkey, 'n' n_name""")
        pins = [pin,dict(pin,name='orders',files=[['a','1'],['b','1']],records=15000000),
                dict(pin,name='customer',records=1500000),dict(pin,name='nation',records=25)]
        original = workload(db)[9]
        widened = original.replace('1994-01-01','1994-02-01')
        rev = learn([original,widened],pins=pins,cached=['a','b'])
        a, = rev['actions']
        assert '1993' not in a['build'] and '1994' not in a['build']
        db.execute('create table revenues as '+a['build'])
        config = dict(pins=pins,examples=rev['examples'],routes=rev['routes'],published=[a['target']])
        queries = [original.replace('1993-10-01','1993-11-01'),
                   widened.replace('1993-10-01','1993-12-01'),
                   original.replace('1993-10-01','1993-10-02'), original.replace("'R'","'A'")]
        reads = lookup(config, queries)
        for sql,(_,rewrite) in zip(queries[:2],reads[:2],strict=True):
            verify('customer months',run(db,sql),run(db,rewrite.replace('@state','revenues')))
        assert reads[2:]==[None,None]
        changed = [dict(pin, snapshot='changed'),*pins[1:]]
        assert lookup(dict(config,pins=changed),queries[:2])==[None,None]
        # Supplier exclusions leave the large partsupp join and DISTINCT
        # intact. An inexpensive build alone must not justify admission.
        db.execute('''create table supplier(s_suppkey bigint,s_comment varchar);
          create table part(p_partkey bigint,p_brand varchar,p_type varchar,p_size integer);
          create table partsupp(ps_partkey bigint,ps_suppkey bigint)''')
        suppliers = [dict(pin,name=name,records=n) for name,n in
                     [('supplier',100000),('part',2000000),('partsupp',8000000)]]
        complaint = workload(db)[15]
        test = learn([complaint,complaint.replace('Brand#45','Brand#23')],pins=suppliers)
        assert test['counts']==[2] and not test['actions']
        # A shared supplier projection must preserve the factored inventory
        # plan and NOT IN semantics even for unmatched and NULL keys.
        db.execute("""alter table supplier add column s_nationkey integer;
          alter table partsupp add column ps_availqty integer;
          alter table partsupp add column ps_supplycost decimal(15,2);
          create view units_supplier as select *,case when s_suppkey=1 then 'supplier-0'
            else 'supplier-1' end filename from supplier;
          insert into supplier values (1,'fine',1),(2,'Customer x Complaints',88),(3,NULL,1);
          insert into partsupp values (1,1,10,5),(1,2,3,4),(1,3,1,12);
          insert into part values (1,'Brand#11','STEEL',49);
          insert into nation values (1,'n')""")
        paths=[[f'supplier-{i}','v'] for i in range(50)]
        shared_pins=[dict(p,files=paths) for p in suppliers]+[pins[-1]]
        inv=workload(db)[10]
        hist=[inv,complaint,inv.replace('GERMANY','PERU'),complaint.replace('Brand#45','Brand#44')]
        opts=dict(pins=shared_pins,cached=[f for f,_ in paths]+['a'])
        assert not learn(hist[:1],**opts)['actions']
        early,=learn(hist[:2],**opts)['actions']
        assert len(early['readers'])==2
        assert not learn(hist,budget=0,**opts)['actions']
        shared=learn(hist,**opts)
        projection,=shared['actions']
        assert len(projection['readers'])==2
        config=dict(pins=shared_pins,examples=shared['examples'],routes=shared['routes'],
                    published=[projection['target']])
        strict = dict(opts, prebuild=True, sharedInputsOnly=True)
        assert not learn([inv,inv],**strict)['actions']
        initial, = learn(hist[:2],**strict)['actions']
        assert len(initial['target']['files'])==50
        db.execute('create table old_support as '+initial['build'])
        db.execute("update supplier set s_comment='fine' where s_suppkey=2")
        new_paths=[paths[0],['supplier-1','new'],*paths[2:]]
        strict.update(pins=[dict(shared_pins[0],files=new_paths,snapshot='new'),*shared_pins[1:]],
                      previous=[initial['target']])
        updated, = learn(hist[:2],**strict)['actions']
        assert updated['rebuild']==['supplier-1'] and len(updated['keep'])==49
        db.execute('create table updated_support as '+updated['build'].replace('@old','old_support'))
        assert db.execute('from updated_support order by all').fetchall()==db.execute(
            'select * from ('+initial['build']+') order by all').fetchall()
        db.execute("update supplier set s_comment='Customer x Complaints' where s_suppkey=2")
        changed=[*shared_pins[:-1],dict(shared_pins[-1],snapshot='other')]
        queries=[inv.replace('GERMANY','n'),complaint.replace('Brand#45','Brand#33')]
        fallback=lookup(dict(config,pins=changed),queries)
        assert fallback[0][0]=='' and fallback[1] is None
        for null_key in (False,True):
            if null_key:
                db.execute("insert into supplier values (NULL,'Customer Complaints',99)")
            db.execute('create or replace table support as '+projection['build'])
            for sql,(producer,rewrite) in zip(queries,lookup(config,queries),strict=True):
                assert producer==projection['target']['id']
                verify('supplier',run(db,sql),run(db,rewrite.replace('@state','support')))
        db.execute("""drop view orders;
          drop table units_orders;
          create table units_orders as select * from (values
            (10,1,'express requests'),(10,2,'requests express'),(10,3,'requests express'),
            (10,4,'plain'),(10,5,NULL),(11,6,'express only'),(11,7,'requests unusual'),
            (11,NULL,'unusual deposits'),(11,8,'xrequests yexpress'),(11,9,'deposits unusual')
          ) t(o_custkey,o_orderkey,o_comment);
          create view orders as from units_orders""")
        q13=workload(db)[12]
        patterns=[q13.replace('special%requests',pair) for pair in
                  ['requests%express','express%requests','deposits%unusual','requests%unusual','new%word']]
        # A full 15M-row grouping has a 300 ms setup floor. Require
        # enough observed savings before exercising the admitted reader.
        assert not learn(patterns[:2],pins=pins,cached=['a','b'])['actions']
        comment_plan=learn([],pins=pins,cached=['a','b'],history=[
            dict(query=parsed(db,s),micros=800000,producer=None) for s in patterns[:2]])
        comment,=comment_plan['actions']
        db.execute('create table details as '+comment['build'])
        config=dict(pins=pins,examples=comment_plan['examples'],routes=comment_plan['routes'],
                    published=[comment['target']])
        rewrites=lookup(config,patterns)
        assert rewrites[-1] is None
        for sql,(_,rewrite) in zip(patterns[:-1],rewrites[:-1],strict=True):
            verify('comment pairs',run(db,sql),run(db,rewrite.replace('@state','details')))
        db.execute("""drop view units_supplier; drop table supplier;
          create table supplier as select s_suppkey, 's' s_name, 'a' s_address,'p' s_phone
            from (values(1),(2),(3)) t(s_suppkey);
          drop table units_lineitem;
          drop table lineitem;
          create table units_lineitem as select l_suppkey, l_shipdate,
            amount::decimal(15,2) l_extendedprice,0.10::decimal(15,2) l_discount
            from (values (1,date '1996-01-31',50),(1,date '1996-02-10',60),
              (2,date '1996-02-28',110),(3,date '1996-04-01',150)) t(l_suppkey,l_shipdate,amount);
          create view lineitem as from units_lineitem""")
        q15=workload(db)[14]
        intervals=[q15,q15.replace('1996-01-01','1996-02-01'),q15.replace('1996-04-01','1996-03-01'),
                   q15.replace('1996-01-01','1996-01-15')]
        sp=[pin,suppliers[0]]
        mv=learn([],pins=sp,history=[dict(query=parsed(db,s),micros=900000,producer=None) for s in intervals[:2]])
        item,=mv['actions']
        db.execute('create table months as '+item['build'])
        config=dict(pins=sp,examples=mv['examples'],routes=mv['routes'],published=[item['target']])
        reads=lookup(config,intervals)
        assert reads[-1] is None
        for sql,(_,rewrite) in zip(intervals[:-1],reads[:-1],strict=True):
            verify('monthly maxima',run(db,sql),run(db,rewrite.replace('@state','months')))
        print('comment pairs, monthly maxima, customer revenue, scheduling, online admission, cache gate, budget, shared daily rollup, drift, invalidation and expiry OK')


if __name__ == '__main__':
    main()
