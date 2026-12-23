"""Execute every generated factor independently of the cost model.

Run after lake build SummonDB.Portfolio.JoinFactors. Requires the same
DuckDB version as portfolio.py and does not need any datasets on disk.
"""
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from portfolio import ROOT, connect, encoded, run, verify
from portfolio_online import parsed

DRIVER = """
import SummonDB.Portfolio.JoinFactors
open Lean SummonDB.Portfolio.Fold
def main : IO Unit := do
  let raw ← (← IO.getStdin).getLine
  let .ok qs := Json.parse raw >>= fromJson? | throw (IO.userError "queries")
  let cs := joinFactors qs true
  for (c,j) in cs.zipIdx do
    let mut pairs := #[]
    for (d,k) in cs.zipIdx do
      if k <= j then continue
      for (i,_) in c.readers do
        if let some s := JoinFactors.combine qs[i]! c d i then
          pairs := pairs.push (Json.arr #[toJson i,toJson k,toJson s])
    IO.println (Json.arr #[toJson c.fact,toJson c.build,toJson c.readers,toJson pairs]).compress
"""


def plans(db, qs):
    with TemporaryDirectory() as tmp:
        driver = Path(tmp)/'Check.lean'
        driver.write_text(DRIVER)
        result = subprocess.check_output(['lake', 'env', 'lean', '--run', driver],
                                         cwd=ROOT, text=True,
                                         input=encoded([parsed(db,q) for q in qs])+'\n')
        return [json.loads(line) for line in result.splitlines()]


def main():
    with connect() as db:
        db.execute("""
            CREATE TABLE units_x AS FROM (VALUES
                ('a',1,'abc'),('a',1,'abc'),('b',1,'abc'),('a',NULL,'abc'),
                ('a',2,'def'),('b',3,'xyz'),('a',4,NULL)
            ) t(filename,k,g);
            CREATE TABLE units_y AS FROM (VALUES
                ('y',1,1),('y',1,1),('y',2,3),('y',3,4),('y',4,4),('y',NULL,2)
            ) t(filename,k,j);
            CREATE TABLE units_z AS FROM (VALUES
                ('z',1,1.25),('z',1,1.25),('z',1,NULL),('z',3,NULL),('z',4,0.50)
            ) t(filename,j,v);
            CREATE VIEW x AS SELECT k,g FROM units_x;
            CREATE VIEW y AS SELECT k,j FROM units_y;
            CREATE VIEW z AS SELECT j,v FROM units_z
        """)
        q = """SELECT a.g, sum(c.v) AS revenue, count(*) AS n, count(c.v) AS nonnull
               FROM x a INNER JOIN y b ON a.k=b.k JOIN z c ON b.j=c.j
               WHERE (a.g != '__relation' OR a.g IS NULL) AND b.k IN (1,2,3,4)
               GROUP BY a.g ORDER BY g"""
        alias = q.replace('a.', 'u.').replace('x a ', 'x u ').replace('__relation', 'xyz')
        plain = """SELECT count(*), count(b.k), sum(a.k)
                   FROM x a, y b WHERE a.k=b.k AND a.k > 100"""
        same = plain.replace('a.k > 100','b.k = b.j')
        both = """SELECT sum(a.k) AS left_total, sum(b.j) AS right_total,
                         count(a.k) AS nl, count(b.j) AS nr, count(*) AS n
                  FROM x a JOIN y b ON a.k=b.k"""
        qs = [q,alias,plain,plain.replace('100','0'),same,both]
        reject = [q.replace('INNER JOIN','LEFT JOIN'), q.replace('sum(c.v)','sum(DISTINCT c.v)'),
                  q.replace("a.g != '__relation'", "random() > 0.25"),
                  q.replace('a.k=b.k','a.k>b.k')]
        cs = plans(db, qs + reject)
        assert cs and any(' AS __factor_input1' in build for _,build,_,_ in cs)
        assert any({i for i,_ in readers} == {0,1} for _,_,readers,_ in cs)
        for j,(fact,build,_,_) in enumerate(cs):
            db.execute(f'CREATE TABLE cached{j} AS ' + build.replace('@unit','units_'+fact))
        assert any('__factor.__measure' in sql and '__other.__measure' in sql
                   for _,_,_,pairs in cs for _,_,sql in pairs)
        expected = [run(db,s) for s in qs]
        seen = set()
        paired = set()
        for j,(_,_,readers,pairs) in enumerate(cs):
            for i,sql in readers:
                seen.add(i)
                verify(i,expected[i],run(db,sql.replace('@state',f'cached{j}')))
            for i,k,sql in pairs:
                paired.add(i)
                sql = sql.replace('@state',f'cached{j}').replace('@other',f'cached{k}')
                verify(i,expected[i],run(db,sql))
        assert seen == paired == set(range(len(qs))), (seen,paired)
        print('Inner join factors, aliases, multiplicity, NULLs, empty input and pairs OK')


if __name__ == '__main__':
    main()
