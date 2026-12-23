"""Continuous paired SF100 stream with equal frequency and stratified bindings."""
import argparse
from datetime import date,timedelta
from decimal import Decimal
import json
from pathlib import Path
from random import Random
import re
import tempfile
from time import perf_counter

from portfolio import connect, ms, run, verify, workload
from portfolio_bindings import extended_parameters
from portfolio_http import HttpFixture
from portfolio_online import Materializer

WINDOWS={4:('1993-07-01','1993-10-01'),10:('1993-10-01','1994-01-01'),
         14:('1995-09-01','1995-10-01'),15:('1996-01-01','1996-04-01')}
WINDOWS.update({q:('1994-01-01','1995-01-01') for q in (5,6,12,20)})
START=date(1992,1,1)


def wide(q,rng,band):
    params=extended_parameters(q,rng)
    if q in WINDOWS:
        days=rng.randint(*[(1,7),(28,92),(180,365),(540,1460)][band])
        begin=START+timedelta(days=rng.randrange(2406-days))
        end=begin+timedelta(days=days)
        params.update(zip(WINDOWS[q],(begin.isoformat(),end.isoformat())))
    if q in (1,3):
        key='1998-09-02' if q==1 else '1995-03-15'
        params[key]=(START+timedelta(days=60+band*570+rng.randrange(570))).isoformat()
    if q in (7,8):
        width=[1,2,3,5][band]
        year=rng.randint(1992,1999-width)
        params.update({'1995-01-01':f'{year}-01-01','1996-12-31':f'{year+width-1}-12-31'})
    if q==6:
        params['l_quantity < 24']=f'l_quantity < {rng.randint(3,50)}'
        lo=rng.randint(0,8)
        hi=rng.randint(lo+1,10)
        params['0.05'],params['0.07']=f'0.{lo:02d}',f'0.{hi:02d}'
    if q==18:
        params['> 300']=f'> {rng.randint(*[(220,249),(250,279),(280,300),(301,325)][band])}'
    return params


def cases(templates,epochs,seed):
    assert len(templates)==22 and epochs%4==0
    rng=Random(seed)
    seen=set()
    for epoch in range(epochs):
        if not epoch%4:
            # Each shape visits all four strata per four passes. Rotate
            # the initial strata so one pass never gets only long ranges.
            offsets=list(range(22))
            rng.shuffle(offsets)
        order=list(range(1,23))
        rng.shuffle(order)
        for q in order:
            band=(offsets[q-1]+epoch)%4
            original=templates[q-1]
            for _ in range(2000):
                params=wide(q,rng,band)
                pattern='|'.join(map(re.escape,sorted(params,key=len,reverse=True)))
                if not all(k in original for k in params):
                    raise ValueError((q,params))
                sql=re.sub(pattern,lambda m:params[m[0]],original)
                identity=(q,tuple(sorted(params.values()))) if q==7 else sql
                if sql!=original and identity not in seen:
                    seen.add(identity)
                    break
            else:
                raise ValueError(f'Q{q} exhausted distinct substitutions')
            yield epoch+1,q,band,params,sql


def encode(v):
    if isinstance(v,date):
        return {'date':v.isoformat()}
    if isinstance(v,Decimal):
        return {'decimal':str(v)}
    raise TypeError(type(v))


def decode(d):
    if set(d)=={'date'}: return date.fromisoformat(d['date'])
    if set(d)=={'decimal'}: return Decimal(d['decimal'])
    return d


def experiment(args,adaptive):
    name='adaptive' if adaptive else 'direct'
    path=args.out
    refs=path/'reference.jsonl'
    with HttpFixture(args.fixture) as http, connect() as db, tempfile.TemporaryDirectory() as tmp:
        db.execute("set memory_limit='8GB'; set max_temp_directory_size='32GB'; set preserve_insertion_order=false")
        http.configure(db,4096)
        pins=http.bind(db)
        templates=workload(db)
        trace=[]
        width=5 if args.quick else 22
        start=perf_counter()
        m=Materializer(db,pins,Path(tmp),http,128<<20,3 if args.quick else 6,156) if adaptive else None
        try:
            with refs.open('r' if adaptive else 'w') as answers, (path/(name+'.jsonl')).open('w') as log:
                for epoch,q,band,params,sql in cases(templates,args.epochs,args.seed):
                    if args.quick and q not in (2,6,11,12,16): continue
                    print(name,epoch,q,flush=True,end=' ')
                    if m:
                        saved=json.loads(next(answers),object_hook=decode)
                        assert sql==saved['sql']
                        result,info=m.execute(sql)
                        verify(q,(0,[tuple(c) for c in saved['cols']],saved['rows']),result)
                    else:
                        result=run(db,sql)
                        info=dict(ms=result[0],hit=None,generation=0)
                        print(json.dumps(dict(sql=sql,cols=result[1],rows=result[2]),default=encode),file=answers,flush=True)
                    r=dict(epoch=epoch,tag=f'Q{q}',band=band,params=params,rows=len(result[2]),**info)
                    trace.append(r)
                    print(json.dumps(r),file=log,flush=True)
                    print(round(info['ms']),info['hit'],flush=True)
                    if len(trace)%width==0:
                        print('pass',name,epoch,round(sum(t['ms'] for t in trace[-width:])),
                              sum(bool(t['hit']) for t in trace[-width:]),flush=True)
                if m:
                    assert not answers.readline()
        finally:
            if m: m.close()
        report=dict(elapsed_ms=ms(start),trace=trace,jobs=m.jobs if m else [],http=http.stats(db))
        (path/(name+'.json')).write_text(json.dumps(report))
        return report


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('fixture',type=Path)
    p.add_argument('out',type=Path)
    p.add_argument('--epochs',type=int,default=40)
    p.add_argument('--seed',type=int,default=20261221)
    p.add_argument('--arm',choices=['direct','adaptive','both'],default='both')
    p.add_argument('--quick',action='store_true')
    args=p.parse_args()
    if args.quick: args.epochs=4
    args.out.mkdir(parents=True,exist_ok=True)
    if args.arm!='adaptive':
        experiment(args,False)
    if args.arm!='direct':
        experiment(args,True)
