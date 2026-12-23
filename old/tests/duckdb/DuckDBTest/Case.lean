import SummonDB.IR.Expressions.Builtin

open SummonDB

namespace DuckDBTest.IR

-- Generated with DuckDB 2.0.1 using tests/duckdb/case.sql in headerless CSV mode.
private def casePairs : Array (Char × Char × Char) :=
  ((include_str "case.csv").trim.splitOn "\n").toArray.filterMap fun row =>
    match (row.splitOn ",").mapM String.toNat? with
    | some [c,l,u] => some (Char.ofNat c, Char.ofNat l, Char.ofNat u)
    | _ => none

#guard casePairs.size == 2880

def lower : Builtin := .mapChars (casePairs.filterMap fun (c,l,_) => if c == l then none else some (c,l))
def upper : Builtin := .mapChars (casePairs.filterMap fun (c,_,u) => if c == u then none else some (c,u))

end DuckDBTest.IR
