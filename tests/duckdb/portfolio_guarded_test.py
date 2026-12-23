"""Check the Lean candidates and their guard contract against DuckDB 2.0.1.

Run after lake build SummonDB.Portfolio.Guarded.
"""
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from portfolio import ROOT, connect, describe, quote, workload


def candidates(db, sqls):
    # Exercise the actual candidate generator without assuming online admission.
    queries = []
    for sql in sqls:
        canonical, = db.execute("select json_deserialize_sql(json_serialize_sql(?))", [sql]).fetchone()
        types = [kind for _, kind in describe(db, sql)]
        queries.append(f"Query.mk {json.dumps(canonical)} .null {json.dumps(types)}")
    src = """import SummonDB.Portfolio.Guarded
open Lean SummonDB.Portfolio.Fold
#eval show IO Unit from do
  let qs := [""" + ",".join(queries) + """]
  for c in guardedPlans qs do
    IO.println (toJson (c.fact,c.build,c.readers)).compress
"""
    result = subprocess.check_output(["lake", "env", "lean", "--stdin"], input=src, text=True, cwd=ROOT)
    return [json.loads(line) for line in result.splitlines()]


def test():
    with connect() as db, TemporaryDirectory() as tmp:
        db.execute("call dbgen(sf=0)")
        db.execute("""
            create or replace table part(p_partkey bigint,p_name varchar);
            insert into part values (1,'green green greener'),(1,'greener'),(1,'green'),(1,null);
            create or replace table lineitem as
                select 1::bigint l_partkey,1::bigint l_suppkey,1::bigint l_orderkey,
                       100::decimal(15,2) l_extendedprice, 0.15::decimal(15,2) l_discount,
                       2::decimal(15,2) l_quantity, i::varchar filename from range(2) t(i);
            create or replace table orders as select 1 o_orderkey, date '1995-09-01' o_orderdate;
            create or replace table supplier as select 1 s_suppkey,1 s_nationkey;
            create or replace table nation as select 1 n_nationkey, 'GERMANY' n_name;
            create or replace table partsupp as
                select i::bigint ps_partkey,1 ps_suppkey,1 ps_availqty,1::decimal(15,2) ps_supplycost
                from range(1,301) t(i);
            insert into partsupp values (1,1,1,99),(null,1,1,50),(301,1,1,null);
        """)
        templates = workload(db)
        q9, q11 = templates[8], templates[10]
        sqls = [q9, q9.replace("green", "greener"), q9.replace("green", "ree"),
                q9.replace("green", "gre_n"), q11, q11.replace("0.0001000000", "0.0100000000"),
                q11.replace("GERMANY", "PERU"), q11.replace("0.0001000000", "0.1")]
        offers = candidates(db, sqls)
        assert len(offers) == 2
        covered = set()
        for fact, (build, readers) in offers:
            path = quote(Path(tmp) / (fact + ".parquet"))
            db.execute(f"copy ({build.replace('@unit', fact)}) to {path} (format parquet)")
            db.execute(f"create or replace view retained as from read_parquet({path})")
            for i, route in readers:
                covered.add(i)
                guard, read = route.replace("@state", "retained").split("\n-- @guarded-reader\n")
                ok = db.execute(guard).fetchall()
                assert ok == [(i not in (2, 4),)], (i, ok)
                direct = db.execute(sqls[i]).fetchall()
                if not ok[0][0]:
                    # Substring without dictionary coverage or tied values beyond the prefix.
                    assert direct and db.execute(read).fetchall() != direct
                    continue
                assert describe(db, read) == describe(db, sqls[i])
                assert db.execute(read).fetchall() == direct
                if i == 5:
                    assert len(direct) == 2
                    db.execute("""create or replace view retained as
                        select 1 inventory_pos, 'GERMANY' n_name, 1 amount,
                        999999999999999999999999999999999999::decimal(38,2) subtotal""")
                    assert db.execute(guard).fetchall() == [(False,)]
                    db.execute(f"create or replace view retained as from read_parquet({path})")
        assert covered == {0, 1, 2, 4, 5, 6}
        print("Dictionary and inventory prefix tests passed")


if __name__ == "__main__":
    test()
