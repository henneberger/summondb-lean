"""Exercise real online order-unit admission with new date and mode bindings."""
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

from portfolio import connect, run, verify, workload
from portfolio_balanced import cases
from portfolio_http import HttpFixture
from portfolio_online import Materializer


def main(root):
    with HttpFixture(root) as http, connect() as db, TemporaryDirectory() as tmp:
        http.configure(db,4096)
        db.execute("set memory_limit='8GB'; set preserve_insertion_order=false")
        pins = http.bind(db)
        queries = [sql for _,i,_,_,sql in cases(workload(db),12,20261222) if i==12]
        assert len(set(queries))==12
        worker = Materializer(db,pins,Path(tmp),http,128<<20,interval=2)
        answers = []
        try:
            for sql in queries:
                actual,info = worker.execute(sql)
                print(len(answers)+1,info['ms'],info['hit'],flush=True)
                answers.append((actual,info))
        finally:
            worker.close()
        print(json.dumps([dict(observed=j['observed'],published=j['published'],
                               bytes=j['bytes'],states=j['states']) for j in worker.jobs]),flush=True)
        for sql,(answer,_) in zip(queries,answers,strict=True):
            verify(12,run(db,sql),answer)
        assert not answers[0][1]['hit'] and any(info['hit'] for _,info in answers)
        print('12/12 verified')


if __name__=='__main__':
    main(Path(sys.argv[1]))
